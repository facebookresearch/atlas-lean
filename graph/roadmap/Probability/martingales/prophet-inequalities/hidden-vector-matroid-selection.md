# Hidden-vector matroid selection against worst order, as a statement

For every matroid on all $n$ labels there are a finite seed law and an online rule, fixed before the weights, that sees the weights of a seed-chosen set of labels in advance and never accepts those labels, keeps every accepted set independent, and earns, in expectation over the seed, at least $2^{-293}$ times the offline optimum against the worst arrival order for each seed.

Let $n \ge 0$ and let $M$ be a [matroid](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md) whose ground set is all of $[n] = \{0, \dots, n-1\}$. Then there exist a number $b \ge 0$ of [seed bits](bit-seed.md), a [probability measure](../../foundations/probability-measures/is-probability-measure.md) $\nu$ on the finite set $\{0,1\}^b$ of seeds, and a [hidden-vector rule](hidden-rule.md) $A$ with $b$ seed bits such that conditions 1 and 2 below hold.

Here $A$ consists of a mask $r \mapsto J(r) \subseteq [n]$ and a measurable [one-sample core rule](one-sample-rule.md), an [irrevocable prefix rule](online-matroid-prefix-rule.md). Given a seed $r$ and a weight vector $w \in \mathbb{R}^n$, at each arrival the core makes a Boolean decision from the seed, the [observed vector](observed.md), equal to $w_e$ for $e \in J(r)$ and to $0$ otherwise, and the labelled weights of the arrivals up to and including the current one. A label of $J(r)$ is never accepted. For an [arrival order](arrival-order.md) $\pi$ of $[n]$ and $t \ge 0$, write $A_t(r, w, \pi)$ for the [labels accepted](accepted-through-2.md) among the first $t$ arrivals, and $R_A(r, w, \pi) = \sum_{e \in A_n(r, w, \pi)} w_e$ for the [reward](reward-2.md).

1. For every $w \in [0, \infty)^n$, every seed $r$, every arrival order $\pi$ and every $t \ge 0$, the set $A_t(r, w, \pi)$ is independent in $M$. In other words, $A$ is [feasible](feasible-3.md) for $M$.
2. For every $w \in [0, \infty)^n$,

    $$
    \int_{\{0,1\}^b} \min_{\pi} R_A(r, w, \pi)\, d\nu(r) \ \ge\ 2^{-293}\, \mathrm{OPT}_M(w),
    $$

    where the minimum runs over all arrival orders of $[n]$ and $\mathrm{OPT}_M(w)$ is the [offline optimum](offline-optimum.md), the largest total weight of an independent set of $M$.

The number of seed bits, $\nu$, the mask and the core depend only on $M$, not on $w$. The minimum over orders is inside the integral, so the order may depend on the seed.

## Depends on

- [Matroids](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Bit Seed](bit-seed.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Irrevocable matroid prefix rules](online-matroid-prefix-rule.md)
- [One Sample Rule](one-sample-rule.md)
- [Hidden Rule](hidden-rule.md)
- [Observed](observed.md)
- [Arrival Order](arrival-order.md)
- [Accepted Through](accepted-through-2.md)
- [Reward](reward-2.md)
- [Feasible](feasible-3.md)
- [Offline Optimum](offline-optimum.md)

## Proof depends on

- [Geometric rounding of weights and the matroid optimum](geometric-rounding-matroid-optimum.md)
- [Single-choice maximum branch of hidden-vector matroid selection](hidden-vector-maximum-branch.md)
- [Main branch of hidden-vector matroid selection](hidden-vector-main-branch.md)

## Remarks

Babaioff, Immorlica, Kempe and Kleinberg (2018), defining the matroid secretary problem, wrote: "We leave as an open question the existence of constant-competitive algorithms for general matroids." (J. ACM 65 (2018), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary" (September 23, 2026, Proposition 2.1). The source is a preprint; no published version is listed. Singla claims a resolution of the matroid secretary conjecture in an independent preprint, "The Matroid Secretary Conjecture is True" (arXiv:2609.14555, 2026); it too is a preprint with no published version listed.

- [Claimed statement: `OAI.MatroidProphet.Assigned.hidden_vector`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidSecretary.lean#L137-L239)
- [Formalization scope](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/111.md)

## Sources

- [Pinned proof of `OAI.MatroidProphet.hidden_vector`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Main.lean#L33-L58), packaged as [`OAI.MatroidProphet.Assigned.hidden_vector`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Contracts.lean#L52-L53) in the solution module `OAI.Probability.MatroidSecretary.Main`; [the equal-probability branch rule and its feasibility](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/BranchMix.lean#L73-L104).
- [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/MatroidSecretary.json); [October 10, 2026 kernel-check receipt, `MatroidSecretary`](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json); [corresponding public job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38051470892/job/114211362847).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf): Proposition 2.1 and the remarks after it, p. 4; §3.1, pp. 5–6; §6.4 and the proof of Proposition 2.1, pp. 22–23. The manuscript is a preprint.
- M. Babaioff, N. Immorlica, D. Kempe and R. Kleinberg, *Matroid Secretary Problems*, J. ACM 65(6) (2018), [DOI](https://doi.org/10.1145/3212512), abstract.
- S. Singla, *The Matroid Secretary Conjecture is True*, [arXiv:2609.14555v2](https://arxiv.org/abs/2609.14555v2) (2026), abstract. The source is a preprint; no published version is listed.
