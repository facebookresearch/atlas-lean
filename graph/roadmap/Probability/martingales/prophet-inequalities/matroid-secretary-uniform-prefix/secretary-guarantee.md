# Matroid secretary guarantee after a uniform observation prefix

Let $n\ge 0$ and let $M$ be a matroid whose ground set is all the labels $E=\{0,\ldots,n-1\}$. There are a probability law $\nu$ on a finite seed set and a [measurable secretary rule](../secretary-rule.md), chosen for $M$ before the weights are fixed. For a seed $q$, the rule rejects the first $K(q)$ arrivals, where $0\le K(q)\le n$. At each remaining arrival it uses only $q$ and the labelled weight prefix through that arrival. For every seed, every nonnegative weight vector, every permutation, and every prefix, the accepted set is independent in $M$.

Fix nonnegative weights $w:E\to\mathbb R$. On any probability space, let $Q$ be a measurable seed with law $\nu$, let $\sigma$ be a measurable [uniform reference permutation](../uniform-arrival-law.md) independent of $Q$, and let $\pi$ be any measurable actual permutation. Assume the first $K(Q)$ labels of $\pi$ and $\sigma$ coincide in order almost surely. Let $R(Q,w,\pi)$ be the [sum of the actual accepted weights](../reward-3.md). Then $R(Q,w,\pi)$ is integrable and

$$
\mathbb E[R(Q,w,\pi)]\ \ge\ 2^{-293}\max_{I\,\text{independent in }M}\ \sum_{e\in I} w(e).
$$

The maximum includes the empty independent set. No independence condition is imposed on the suffix of $\pi$, and the weights are fixed before any seed or order is sampled.

## Depends on

- [Matroids](../../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Probability measures](../../../foundations/probability-measures/is-probability-measure.md)
- [Secretary rule](../secretary-rule.md)
- [Secretary experiment](../experiment.md)
- [Same prefix](../same-prefix.md)
- [Uniform arrival law](../uniform-arrival-law.md)
- [Secretary-rule feasibility](../feasible-4.md)
- [Secretary reward](../reward-3.md)
- [Offline optimum](../offline-optimum.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): expectation and integrability.
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Weights](../weights.md)
- [Arrival order](../arrival-order.md)
- [Inclusive labelled history](../history.md)

## Proof depends on

- [Hidden-vector matroid selection against worst order](../hidden-vector-matroid-selection.md)

## Expansion

- Isolate the fixed-length prefix set law (`uniform_prefix_atom`) and the binomial mixture for the observed mask (`predrawn_mask_prefix_integral`), distinguishing the law given the length from the law after averaging it. Include the empty ground set and the zero- and full-length cases.
- Isolate the finite conditional-table reconstruction (`conditional_table_joint`), including the fallback on null fibers. Then state the concrete branch-and-mask joint law (`source_random_prefix_joint_law`) and the decoded-source law and almost-sure mask agreement (`coupling_source_law` and `coupling_mask_ae`).
- Isolate the inclusive-history and side-information agreement used by guarded replay, both accepted-set identities (`reconstructed_acceptedThrough` and `reconstructed_acceptedThrough_of_mismatch`), and the law transport and integral comparison (`reconstructed_product_lower`). Retain the distinction between pointwise feasibility and almost-sure mask agreement. Supply settling evidence for each interface before adding it as a statement page.

## Remarks

Claimed statement: [`OAI.MatroidProphet.Assigned.secretary`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidSecretary.lean#L213-L242), the comparison input (the proposition is at lines 213–227; the assignment at lines 241–242 is a placeholder). The [family 111 scope note](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/111.md#scope) describes the related one-sample and hidden-vector results.

Babaioff, Immorlica, Kempe and Kleinberg wrote of the ordinary matroid secretary problem: “We leave as an open question the existence of constant-competitive algorithms for general matroids” (*J. ACM* 65 (2018), abstract). In the ordinary problem the entire permutation is uniform, not only the rejected prefix. Sahil Singla's independent [arXiv:2609.14555](https://arxiv.org/abs/2609.14555) (2026), abstract, claims a resolution for ordinary random arrivals. That source is a preprint.

## Sources

- OpenAI, pinned solution [`OAI.MatroidProphet.Assigned.secretary`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Contracts.lean#L118-L119), which uses the proof [`OAI.MatroidProphet.secretary`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Secretary/Final.lean#L18-L24), at commit `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`; [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidSecretary.json).
- [MatroidSecretary kernel receipt, 10 October 2026](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json).
- OpenAI, [*One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), preprint dated 23 September 2026, §7, Corollary 7.1 and (7.1)–(7.2), pp. 24–25.
- M. Babaioff, N. Immorlica, D. Kempe and R. Kleinberg, [*Matroid Secretary Problems*](https://doi.org/10.1145/3212512), *J. ACM* 65 (2018), abstract (historical context).
