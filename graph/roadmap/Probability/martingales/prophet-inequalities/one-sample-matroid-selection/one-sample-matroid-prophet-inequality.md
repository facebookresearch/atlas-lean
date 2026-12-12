# One-sample matroid prophet inequality against an almighty adversary

For every integer $n\ge0$ and matroid $M$ with full labelled ground set $[n]=\{0,\ldots,n-1\}$, there exist a finite bit-string seed space, a probability law on it, and a measurable one-sample prefix rule, all fixed by $M$. At an arrival, the rule makes an irrevocable Boolean decision using only the seed, the full sample vector, and the labelled value prefix including the current arrival. For every seed, every nonnegative sample and value vector, every permutation and every prefix, the accepted set is independent in $M$.

On any probability space take measurable sample and value vectors $S,V\in\mathbb R^n$ whose $2n$ coordinates are jointly independent and almost surely nonnegative, with $S_e$ and $V_e$ having the same law for each $e$. Take a measurable seed $R$ independent of $(S,V)$ and distributed according to the prescribed law. Suppose the offline optimum $\operatorname{OPT}_M(V)=\max_{J\text{ independent in }M}\sum_{e\in J}V_e$ is integrable. For every measurable arrival permutation, with no independence requirement from $(S,V,R)$, the reward $\sum_{e\in A}V_e$ of the rule's final accepted set $A$ is integrable and satisfies

$$
\mathbb E\!\left[\sum_{e\in A}V_e\right]\ge 2^{-310}\,\mathbb E[\operatorname{OPT}_M(V)].
$$

The input distributions need not be known to the rule. No coordinatewise integrability assumption is made.

## Depends on

- [Matroids](../../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Irrevocable matroid prefix rules](../online-matroid-prefix-rule.md)
- [Bit Seed](../bit-seed.md)
- [Arrival Order](../arrival-order.md)
- [One Sample Rule](../one-sample-rule.md)
- [One-sample feasibility](../feasible-2.md)
- [Offline Optimum](../offline-optimum.md)
- [Reward](../reward.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): expectation and integrability.
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Weights](../weights.md)
- [Pushforward law of a probability measure](../../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Hidden-vector matroid selection against worst order, as a statement](../hidden-vector-matroid-selection.md)
- [Transfer of a hidden-vector guarantee to a one-sample matroid rule](one-sample-matroid-hidden-vector-transfer.md)
- [Feasibility of the one-sample matroid simulation](one-sample-matroid-simulation-feasible.md)

## Remarks

This adversary can see the entire seed and both full vectors before choosing the order. A [single-threshold prophet inequality](../prophet-inequality-with-a-single-threshold.md) for known distributions does not give this fixed sample-only rule. The [matroid secretary problem](../uniform-prefix-matroid-secretary.md) is a different arrival model. In their 2018 abstract, Babaioff, Immorlica, Kempe and Kleinberg write: “We leave as an open question the existence of constant-competitive algorithms for general matroids.” Singla’s later preprint, arXiv:2609.14555v2, states a guarantee for the random-order secretary model, not the one-sample guarantee here.

- [Claimed statement: `OAI.MatroidProphet.one_sample`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidProphet.lean#L70-L90)
- [Additional challenge formulation: `OAI.MatroidProphet.Assigned.one_sample`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidSecretary.lean#L235-L236)
- [Formalization scope](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/111.md)

## Sources

- [Pinned proof of `OAI.MatroidProphet.one_sample`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Main.lean#L54-L61), invoking [`hiddenVectorChallenge_implies_oneSampleChallenge`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Reduction.lean#L11-L24); [the model and statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Model.lean#L24-L91).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidProphet.json); [October 10, 2026 kernel-check record, `MatroidProphet`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json); [corresponding public job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38040214623/job/114178833533).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), Theorem 1.1, p. 1, and §2, Lemma 2.2, pp. 4–5. The manuscript is a preprint.
- M. Babaioff, N. Immorlica, D. Kempe and R. Kleinberg, *Matroid Secretary Problems*, J. ACM 65(6), article 35 (2018), [DOI](https://doi.org/10.1145/3212512), abstract; S. Singla, *The Matroid Secretary Conjecture is True*, [arXiv:2609.14555v2](https://arxiv.org/abs/2609.14555v2), abstract and §1, Theorem 1.1, for the separate secretary claim. Singla’s source is a preprint.
