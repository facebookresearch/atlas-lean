# Threshold parallel repetition for finite entangled games, as a statement

Take arbitrary nonempty finite question sets $X,Y$ and answer sets $A,B$, a probability distribution on $X\times Y$ that need not be a product, and a Boolean acceptance rule for question/answer pairs. A strategy comprises two positive finite Hilbert-space dimensions, a unit vector in their tensor product, and one local POVM per question, with answer probabilities given by the expectation of the tensor product of POVM elements. Write $v$ for the supremum of the win probability over these strategies.

This is the statement that there exists a universal $\kappa_0>0$ such that whenever $v<1$, $0<\delta<1-v$ and $k\ge1$, the following holds. Ask $k$ independent pairs of questions from the same law. Allow arbitrary finite-dimensional strategies of the same tensor-product form, with each local measurement depending on the entire local question vector and returning a whole answer vector. The probability that at least $\lceil(v+\delta)k\rceil$ coordinates win is at most

$$
\exp\!\left(-\frac{\kappa_0\delta^{13}k}{1+\log(|A||B|)}\right).
$$

The same upper bound holds for the supremum over strategies, without requiring any maximizing strategy. All logarithms here are natural.

**Conventions.** Use finite tensor-product strategies with a shared unit vector and positive semidefinite measurement effects summing to identity, the threshold event for the repeated game, and the supremum over finite positive dimensions.

Quantum analogues of Raz's parallel repetition theorem have been proved for many special classes of games, but, as Yuen (2016) writes, "for general entangled games no parallel repetition theorem was known"; he proved that the entangled value of a two-player game of entangled value less than $1$, repeated $n$ times in parallel, is at most $c_G n^{-1/4}\log n$, and writes that exponential decay "remains an important open problem". A proof of the statement here has been claimed in an OpenAI preprint, "Threshold parallel repetition for finite-dimensional entangled games" (25 September 2026, Theorem 1.1, which claims the rate $\delta^5$; the weaker rate $\delta^{13}$ stated here follows, as the preprint notes in §1.2).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on

- [Finite entangled games and threshold repetition values](finite-entangled-threshold-value.md)

## Expansion

Complete the common strategy and game API using [finite entangled games and threshold repetition values](finite-entangled-threshold-value.md), and verify that the full joint answer-vector law is normalized for every pair of collective measurement inputs. The [checked-answer measurement construction](checked-answer-coarse-grained-povm.md) gives normalization after local averaging and grouping, rather than a separate verification of the full law.

Derive a conditioning estimate starting from the probability of meeting the target threshold. The [shared branch state](checked-answer-branch-state.md) and [conditional answer law](conditioned-coordinate-answer-law.md) give a local measurement representation of the answer statistics at a selected coordinate for fixed checked data. To obtain a legal one-round strategy, show how the players can sample the needed conditioning data and approximate the branch using only their own questions and preshared resources, with error bounds for both the question law and the resulting answer law.

Derive the stated exponential estimate with a universal constant, the thirteenth power of the threshold excess, and the stated answer-alphabet dependence. Establish it uniformly for each finite-dimensional strategy, then pass to the supremum over all such strategies without assuming compactness or attainment.

## Proof depends on

- [Local measurements recover the conditioned coordinate answer law](conditioned-coordinate-answer-law.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.ThresholdParallelRepetition.threshold_parallel_repetition` in the challenge file [lean/ComparatorChallenges/EntangledGames.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EntangledGames.lean#L64-L75), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EntangledGames.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/277.md)
- H. Yuen, *A parallel repetition theorem for all entangled games*, 43rd International Colloquium on Automata, Languages, and Programming (ICALP 2016), LIPIcs 55, Article 77, <https://doi.org/10.4230/LIPIcs.ICALP.2016.77>: abstract and Section 1.
- OpenAI, *Threshold parallel repetition for finite-dimensional entangled games* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Threshold-parallel-repetition-for-finite-dimensional-entangled-games-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
