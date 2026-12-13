package matcher.core;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.function.DoubleConsumer;
import java.util.regex.Pattern;

import org.objectweb.asm.Opcodes;

import matcher.model.classifier.ClassClassifier;
import matcher.model.classifier.ClassifierLevel;
import matcher.model.classifier.ClassifierUtil;
import matcher.model.classifier.RankResult;
import matcher.model.type.ClassEnvironment;
import matcher.model.type.ClassInstance;
import matcher.model.type.FieldInstance;
import matcher.model.type.MethodInstance;
import matcher.model.type.MethodVarInstance;

final class OrderedClassMatching {
	private static final Pattern ORDERED_NAME = Pattern.compile("([a-z]+)(?:_(\\d+))?");
	/** Longest name ordered; longer names would overflow the key. */
	private static final int MAX_ORDERED_NAME_LENGTH = 11;
	/**
	 * Key steps per name step: a class split out of one R8 merged into another ({@code <name>_<class id>}, as named-jar's
	 * unbag transform names them) sorts right after that class, by its class id.
	 */
	private static final long KEY_SCALE = 64;
	private static final int FINGERPRINT_ACCESS = Opcodes.ACC_INTERFACE | Opcodes.ACC_ABSTRACT | Opcodes.ACC_ENUM | Opcodes.ACC_ANNOTATION | Opcodes.ACC_RECORD;
	private static final int MIN_FINGERPRINT_MEMBERS = 3;
	private static final long SHIFT_TOLERANCE = 2 * KEY_SCALE;
	private static final int MAX_SEGMENT_PAIRS = 10_000;
	private static final double WEAK_PROPOSAL_BONUS = 0.05;
	private static final double SEGMENT_MARGIN = 0.085;
	private static final long NEAR_DISTANCE = 256 * KEY_SCALE;
	private static final double ANCHOR_PROGRESS_SHARE = 0.1;

	private final Matcher matcher;
	private final ClassEnvironment env;

	OrderedClassMatching(Matcher matcher) {
		this.matcher = matcher;
		this.env = matcher.getEnv();
	}

	boolean run(ClassifierLevel level, double minScore, DoubleConsumer progressReceiver) {
		double maxScore = ClassClassifier.getMaxScore(level);
		double maxMismatch = maxScore - ClassifierUtil.getRawScore(minScore, maxScore);
		double clarityMaxMismatch = maxScore - ClassifierUtil.getRawScore(minScore * (1 - SEGMENT_MARGIN), maxScore);

		Map<String, PackageClasses> packages = collectPackages();
		Map<ClassInstance, ClassInstance> weakProposals = new IdentityHashMap<>();
		List<Pair> strongProposals = new ArrayList<>();
		int proposalCount = 0;

		for (PackageClasses classes : packages.values()) {
			List<Pair> proposals = findProposals(classes);
			proposalCount += proposals.size();

			List<Pair> candidates = new ArrayList<>(classes.matched);
			candidates.addAll(proposals);
			List<Pair> ordered = longestIncreasingSubsequence(candidates);
			boolean[] strong = findStrong(ordered);

			for (int i = 0; i < ordered.size(); i++) {
				Pair pair = ordered.get(i);

				if (!pair.proposal) {
					if (strong[i]) classes.strongMatches.add(pair);
				} else if (strong[i]) {
					classes.strongProposals.add(pair);
				} else {
					weakProposals.put(pair.a, pair.b);
				}
			}

			strongProposals.addAll(classes.strongProposals);
		}

		Map<ClassInstance, ClassInstance> anchorMatches = scoreStrongProposals(strongProposals, level, minScore, maxScore, maxMismatch,
				progress -> progressReceiver.accept(progress * ANCHOR_PROGRESS_SHARE));
		commit(anchorMatches);

		List<Segment> segments = new ArrayList<>();
		int skippedSegments = 0;

		for (PackageClasses classes : packages.values()) {
			List<Pair> anchors = new ArrayList<>(classes.strongMatches);

			for (Pair pair : classes.strongProposals) {
				if (pair.a.getMatch() == pair.b) anchors.add(pair);
			}

			anchors.sort((x, y) -> Long.compare(x.keyA, y.keyA));
			skippedSegments += buildSegments(classes, anchors, segments);
		}

		Map<ClassInstance, ClassInstance> alignedMatches = new ConcurrentHashMap<>();
		Matcher.runInParallel(segments, segment -> align(segment, weakProposals, level, minScore, maxScore, maxMismatch, clarityMaxMismatch, alignedMatches),
				progress -> progressReceiver.accept(ANCHOR_PROGRESS_SHARE + progress * (1 - ANCHOR_PROGRESS_SHARE)));
		Matcher.sanitizeMatches(alignedMatches);
		commit(alignedMatches);

		Matcher.LOGGER.info("Ordered matching: {} proposals ({} strong), {} segments ({} skipped), matched {} anchor and {} aligned classes",
				proposalCount, strongProposals.size(), segments.size() + skippedSegments, skippedSegments, anchorMatches.size(), alignedMatches.size());

		return !anchorMatches.isEmpty() || !alignedMatches.isEmpty();
	}

	private Map<String, PackageClasses> collectPackages() {
		Map<String, PackageClasses> ret = new HashMap<>();

		for (ClassInstance cls : env.getClassesA()) {
			long key = key(cls);
			if (key < 0) continue;

			PackageClasses classes = ret.computeIfAbsent(packageName(cls), name -> new PackageClasses());

			if (!cls.hasMatch()) {
				if (cls.isMatchable()) classes.unmatchedA.add(new Keyed(cls, key));
			} else {
				ClassInstance match = cls.getMatch();
				long matchKey = key(match);

				if (matchKey >= 0 && packageName(match).equals(packageName(cls))) {
					classes.matched.add(new Pair(cls, match, key, matchKey, false));
				}
			}
		}

		for (ClassInstance cls : env.getClassesB()) {
			long key = key(cls);
			if (key < 0 || cls.hasMatch() || !cls.isMatchable()) continue;

			ret.computeIfAbsent(packageName(cls), name -> new PackageClasses()).unmatchedB.add(new Keyed(cls, key));
		}

		for (PackageClasses classes : ret.values()) {
			classes.unmatchedA.sort((x, y) -> Long.compare(x.key, y.key));
			classes.unmatchedB.sort((x, y) -> Long.compare(x.key, y.key));
		}

		return ret;
	}

	private static long key(ClassInstance cls) {
		if (!cls.isReal() || !cls.isNameObfuscated() || cls.isArray()) return -1;

		String name = cls.getName();
		java.util.regex.Matcher parts = ORDERED_NAME.matcher(name.substring(name.lastIndexOf('/') + 1));
		if (!parts.matches()) return -1;

		String ordered = parts.group(1);
		if (ordered.length() > MAX_ORDERED_NAME_LENGTH) return -1;

		long ret = 0;

		for (int i = 0; i < ordered.length(); i++) {
			ret = ret * 26 + (ordered.charAt(i) - 'a' + 1);
		}

		ret *= KEY_SCALE;
		if (parts.group(2) == null) return ret;

		int classId = parts.group(2).length() > 9 ? Integer.MAX_VALUE : Integer.parseInt(parts.group(2));

		return ret + 1 + Math.min(classId, KEY_SCALE - 2);
	}

	private static String packageName(ClassInstance cls) {
		String ret = ClassInstance.getPackageName(cls.getName());

		return ret != null ? ret : "";
	}

	private static List<Pair> findProposals(PackageClasses classes) {
		Map<String, ClassInstance> uniqueA = uniqueFingerprints(classes.unmatchedA, true);
		Map<String, ClassInstance> uniqueB = uniqueFingerprints(classes.unmatchedB, false);
		Map<ClassInstance, Long> keysB = new IdentityHashMap<>();

		for (Keyed keyed : classes.unmatchedB) {
			keysB.put(keyed.cls, keyed.key);
		}

		List<Pair> ret = new ArrayList<>();

		for (Keyed keyed : classes.unmatchedA) {
			String fingerprint = fingerprint(keyed.cls, true);
			if (fingerprint == null || uniqueA.get(fingerprint) != keyed.cls) continue;

			ClassInstance b = uniqueB.get(fingerprint);
			if (b != null) ret.add(new Pair(keyed.cls, b, keyed.key, keysB.get(b), true));
		}

		return ret;
	}

	private static Map<String, ClassInstance> uniqueFingerprints(List<Keyed> classes, boolean sideA) {
		Map<String, ClassInstance> ret = new HashMap<>();

		for (Keyed keyed : classes) {
			String fingerprint = fingerprint(keyed.cls, sideA);
			if (fingerprint == null) continue;

			if (ret.containsKey(fingerprint)) {
				ret.put(fingerprint, null);
			} else {
				ret.put(fingerprint, keyed.cls);
			}
		}

		return ret;
	}

	private static String fingerprint(ClassInstance cls, boolean sideA) {
		MethodInstance[] methods = cls.getMethods();
		FieldInstance[] fields = cls.getFields();
		if (cls.getStrings().isEmpty() && methods.length + fields.length < MIN_FINGERPRINT_MEMBERS) return null;

		StringBuilder ret = new StringBuilder();
		ret.append(cls.getAccess() & FINGERPRINT_ACCESS).append('|');
		ret.append(token(cls.getSuperClass(), sideA)).append('|');
		ret.append(sortedTokens(cls.getInterfaces(), sideA)).append('|');
		ret.append(methods.length).append('|').append(fields.length).append('|');

		List<String> strings = new ArrayList<>(cls.getStrings());
		strings.sort(null);
		ret.append(String.join("\0", strings)).append('|');

		List<String> descs = new ArrayList<>(methods.length + fields.length);

		for (MethodInstance method : methods) {
			StringBuilder desc = new StringBuilder("(");

			for (MethodVarInstance arg : method.getArgs()) {
				desc.append(token(arg.getType(), sideA)).append(';');
			}

			descs.add(desc.append(')').append(token(method.getRetType(), sideA)).toString());
		}

		for (FieldInstance field : fields) {
			descs.add(token(field.getType(), sideA));
		}

		descs.sort(null);
		ret.append(String.join(",", descs));

		return ret.toString();
	}

	private static String sortedTokens(Collection<ClassInstance> classes, boolean sideA) {
		List<String> tokens = new ArrayList<>(classes.size());

		for (ClassInstance cls : classes) {
			tokens.add(token(cls, sideA));
		}

		tokens.sort(null);

		return String.join(",", tokens);
	}

	private static String token(ClassInstance cls, boolean sideA) {
		if (cls == null) return "-";
		if (cls.isArray()) return token(cls.getElementClass(), sideA) + "[]".repeat(cls.getArrayDimensions());
		if (!cls.isNameObfuscated()) return cls.getName();
		if (!cls.hasMatch()) return "?";

		return "=" + (sideA ? cls.getName() : cls.getMatch().getName());
	}

	private static List<Pair> longestIncreasingSubsequence(List<Pair> pairs) {
		pairs.sort((x, y) -> Long.compare(x.keyA, y.keyA));
		int[] tails = new int[pairs.size()];
		int[] previous = new int[pairs.size()];
		int length = 0;

		for (int i = 0; i < pairs.size(); i++) {
			long keyB = pairs.get(i).keyB;
			int low = 0;
			int high = length;

			while (low < high) {
				int mid = (low + high) >>> 1;

				if (pairs.get(tails[mid]).keyB < keyB) {
					low = mid + 1;
				} else {
					high = mid;
				}
			}

			previous[i] = low > 0 ? tails[low - 1] : -1;
			tails[low] = i;
			if (low == length) length++;
		}

		Pair[] ret = new Pair[length];

		for (int i = length - 1, pos = length > 0 ? tails[length - 1] : -1; i >= 0; i--, pos = previous[pos]) {
			ret[i] = pairs.get(pos);
		}

		return Arrays.asList(ret);
	}

	private static boolean[] findStrong(List<Pair> ordered) {
		int count = ordered.size();
		boolean[] ret = new boolean[count];
		if (count < 3) return ret;

		// a pair is strong if its shift agrees with both neighbours, or with the two next to it at either end of the list
		for (int i = 0; i < count; i++) {
			if (i == 0) {
				ret[i] = sameShift(ordered.get(0), ordered.get(1)) && sameShift(ordered.get(0), ordered.get(2));
			} else if (i == count - 1) {
				ret[i] = sameShift(ordered.get(i), ordered.get(i - 1)) && sameShift(ordered.get(i), ordered.get(i - 2));
			} else {
				ret[i] = sameShift(ordered.get(i), ordered.get(i - 1)) && sameShift(ordered.get(i), ordered.get(i + 1));
			}
		}

		return ret;
	}

	private static boolean sameShift(Pair x, Pair y) {
		return Math.abs((x.keyB - x.keyA) - (y.keyB - y.keyA)) <= SHIFT_TOLERANCE;
	}

	private Map<ClassInstance, ClassInstance> scoreStrongProposals(List<Pair> proposals, ClassifierLevel level, double minScore, double maxScore, double maxMismatch,
			DoubleConsumer progressReceiver) {
		Map<ClassInstance, ClassInstance> ret = new ConcurrentHashMap<>();

		Matcher.runInParallel(proposals, pair -> {
			List<RankResult<ClassInstance>> ranking = ClassClassifier.rank(pair.a, new ClassInstance[] { pair.b }, level, env, maxMismatch);

			if (!ranking.isEmpty() && ClassifierUtil.getScore(ranking.get(0).getScore(), maxScore) >= minScore) {
				ret.put(pair.a, pair.b);
			}
		}, progressReceiver);

		Matcher.sanitizeMatches(ret);

		return ret;
	}

	private static int buildSegments(PackageClasses classes, List<Pair> anchors, List<Segment> segments) {
		List<Keyed> unmatchedA = stillUnmatched(classes.unmatchedA);
		List<Keyed> unmatchedB = stillUnmatched(classes.unmatchedB);
		int skipped = 0;

		for (int i = -1; i < anchors.size(); i++) {
			long lowA = i >= 0 ? anchors.get(i).keyA : Long.MIN_VALUE;
			long lowB = i >= 0 ? anchors.get(i).keyB : Long.MIN_VALUE;
			long highA = i + 1 < anchors.size() ? anchors.get(i + 1).keyA : Long.MAX_VALUE;
			long highB = i + 1 < anchors.size() ? anchors.get(i + 1).keyB : Long.MAX_VALUE;
			List<ClassInstance> segmentA = between(unmatchedA, lowA, highA);
			List<ClassInstance> segmentB = between(unmatchedB, lowB, highB);
			if (segmentA.isEmpty() || segmentB.isEmpty()) continue;

			if ((long) segmentA.size() * segmentB.size() > MAX_SEGMENT_PAIRS) {
				skipped++;
			} else {
				segments.add(new Segment(segmentA, segmentB.toArray(new ClassInstance[0]),
						between(unmatchedA, widen(lowA, -NEAR_DISTANCE), widen(highA, NEAR_DISTANCE)),
						between(unmatchedB, widen(lowB, -NEAR_DISTANCE), widen(highB, NEAR_DISTANCE)).toArray(new ClassInstance[0])));
			}
		}

		return skipped;
	}

	private static long widen(long key, long distance) {
		return key == Long.MIN_VALUE || key == Long.MAX_VALUE ? key : key + distance;
	}

	private static List<Keyed> stillUnmatched(List<Keyed> classes) {
		List<Keyed> ret = new ArrayList<>(classes.size());

		for (Keyed keyed : classes) {
			if (!keyed.cls.hasMatch()) ret.add(keyed);
		}

		return ret;
	}

	private static List<ClassInstance> between(List<Keyed> classes, long low, long high) {
		int start = firstAbove(classes, low);
		List<ClassInstance> ret = new ArrayList<>();

		for (int i = start; i < classes.size() && classes.get(i).key < high; i++) {
			ret.add(classes.get(i).cls);
		}

		return ret;
	}

	private static int firstAbove(List<Keyed> classes, long key) {
		int low = 0;
		int high = classes.size();

		while (low < high) {
			int mid = (low + high) >>> 1;

			if (classes.get(mid).key <= key) {
				low = mid + 1;
			} else {
				high = mid;
			}
		}

		return low;
	}

	private void align(Segment segment, Map<ClassInstance, ClassInstance> weakProposals, ClassifierLevel level, double minScore, double maxScore, double maxMismatch,
			double clarityMaxMismatch, Map<ClassInstance, ClassInstance> out) {
		int countA = segment.a.size();
		int countB = segment.b.length;
		Map<ClassInstance, Integer> indicesB = new IdentityHashMap<>(countB);

		for (int j = 0; j < countB; j++) {
			indicesB.put(segment.b[j], j);
		}

		double[][] scores = new double[countA][countB];

		for (int i = 0; i < countA; i++) {
			ClassInstance a = segment.a.get(i);
			Arrays.fill(scores[i], Double.NaN);

			for (RankResult<ClassInstance> result : ClassClassifier.rank(a, segment.b, level, env, maxMismatch)) {
				double score = ClassifierUtil.getScore(result.getScore(), maxScore);
				if (score >= minScore && weakProposals.get(a) == result.getSubject()) score = Math.min(1, score + WEAK_PROPOSAL_BONUS);

				scores[i][indicesB.get(result.getSubject())] = score;
			}
		}

		// order-preserving alignment: a match gains its score above minScore, skipping a class gains nothing, ties skip
		double[][] best = new double[countA + 1][countB + 1];

		for (int i = 1; i <= countA; i++) {
			for (int j = 1; j <= countB; j++) {
				double value = Math.max(best[i - 1][j], best[i][j - 1]);
				double gain = gain(scores[i - 1][j - 1], minScore);
				if (best[i - 1][j - 1] + gain > value) value = best[i - 1][j - 1] + gain;
				best[i][j] = value;
			}
		}

		for (int i = countA, j = countB; i > 0 && j > 0;) {
			if (best[i][j] == best[i - 1][j]) {
				i--;
			} else if (best[i][j] == best[i][j - 1]) {
				j--;
			} else {
				ClassInstance a = segment.a.get(i - 1);
				ClassInstance b = segment.b[j - 1];
				if (isClearBest(a, b, segment, level, maxScore, clarityMaxMismatch)) out.put(a, b);
				i--;
				j--;
			}
		}
	}

	private static double gain(double score, double minScore) {
		return score >= minScore ? score - minScore : Double.NEGATIVE_INFINITY;
	}

	// lookalikes may sit across anchors, so compare against the unmatched classes near the segment too
	private boolean isClearBest(ClassInstance a, ClassInstance b, Segment segment, ClassifierLevel level, double maxScore, double maxMismatch) {
		double score = Double.NaN;
		double runnerUp = 0;

		for (RankResult<ClassInstance> result : ClassClassifier.rank(a, segment.nearB, level, env, maxMismatch)) {
			double candidateScore = ClassifierUtil.getScore(result.getScore(), maxScore);

			if (result.getSubject() == b) {
				score = candidateScore;
			} else {
				runnerUp = Math.max(runnerUp, candidateScore);
			}
		}

		if (Double.isNaN(score) || runnerUp >= score * (1 - SEGMENT_MARGIN)) return false;

		ClassInstance[] target = { b };

		for (ClassInstance otherA : segment.nearA) {
			if (otherA == a) continue;

			for (RankResult<ClassInstance> result : ClassClassifier.rank(otherA, target, level, env, maxMismatch)) {
				if (ClassifierUtil.getScore(result.getScore(), maxScore) >= score * (1 - SEGMENT_MARGIN)) return false;
			}
		}

		return true;
	}

	private void commit(Map<ClassInstance, ClassInstance> matches) {
		matches.entrySet().removeIf(entry -> entry.getKey().hasMatch() || entry.getValue().hasMatch());

		for (Map.Entry<ClassInstance, ClassInstance> entry : matches.entrySet()) {
			matcher.match(entry.getKey(), entry.getValue());
		}
	}

	private record Keyed(ClassInstance cls, long key) { }

	private record Pair(ClassInstance a, ClassInstance b, long keyA, long keyB, boolean proposal) { }

	private record Segment(List<ClassInstance> a, ClassInstance[] b, List<ClassInstance> nearA, ClassInstance[] nearB) { }

	private static final class PackageClasses {
		final List<Keyed> unmatchedA = new ArrayList<>();
		final List<Keyed> unmatchedB = new ArrayList<>();
		final List<Pair> matched = new ArrayList<>();
		final List<Pair> strongMatches = new ArrayList<>();
		final List<Pair> strongProposals = new ArrayList<>();
	}
}
