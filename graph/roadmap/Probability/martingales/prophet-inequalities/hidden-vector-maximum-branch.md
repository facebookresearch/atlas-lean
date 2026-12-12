# Single-choice maximum branch of hidden-vector matroid selection

A hidden-vector rule that accepts at most one label, the first unobserved positive nonloop outranking every observed one, earns against the worst arrival order at least a quarter of the largest rounded weight of a nonloop, in expectation over a fair observation mask.

This node covers the single-choice branch used to prove [hidden-vector matroid selection against worst order](hidden-vector-matroid-selection.md), for weight concentrated on one label. Let $M$ be a [matroid](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md) on $[n]$, let $w \in [0, \infty)^n$, and let $B = 2^{32}$. Round each weight to $u_e = B^{\lfloor \log_B w_e \rfloor}$ if $w_e > 0$ and $u_e = 0$ if $w_e = 0$, as in [geometric rounding](geometric-rounding-matroid-optimum.md). Label $e$ outranks label $f$ when $\lfloor \log_B w_e \rfloor > \lfloor \log_B w_f \rfloor$, or the two levels are equal and $e < f$. Let $m^*$ be the largest $u_e$ over the nonloops $e$ of $M$, or $0$ if $M$ has none.

The **maximum rule** is the [hidden-vector rule](hidden-rule.md) whose seed is $n$ fair independent bits and whose mask $H$ contains each label independently with probability $\frac12$. It accepts an arriving label $e$ exactly when $e \notin H$, $e$ is a nonloop with $w_e > 0$, $e$ outranks every nonloop $f \in H$ with $w_f > 0$, and no earlier arrival met these conditions. The node's results are:

1. every [accepted set](accepted-through-2.md) of the maximum rule has at most one label and is independent in $M$, for every seed, every $w \ge 0$, every arrival order and every prefix;
2. $\mathbb{E}_H\big[\min_\pi R(H, w, \pi)\big] \ge m^*/4$, where $R(H, w, \pi)$ is the actual weight accepted under the arrival order $\pi$ and the minimum runs over all arrival orders.

## Depends on

- [Matroids](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Hidden Rule](hidden-rule.md)
- [Accepted Through](accepted-through-2.md)
- [Reward](reward-2.md)
- [Arrival Order](arrival-order.md)

## Proof depends on

None.

## Expansion

A good expansion adds a definition page for the maximum rule and theorem pages for its two results, following the source's §3.1 and the pinned formal proof:

1. **The rule:** the first-arrival rule `Maximum.firstRule` with the acceptance test `Maximum.threshold` and the ranking `Maximum.higher` (`Maximum/Basic.lean`), applied to the rounded levels with the mask $H$ as `roundedMaximumHidden` (`BranchMix.lean`, lines 67–71).
2. **Feasibility:** `Maximum.maximumHidden_feasible` (`Maximum/Basic.lean`, lines 183–198).
3. **The guarantee:** the two mask events in the source's argument, the top two positive nonloops unmasked and masked with probability $\frac14$ and a single positive nonloop unmasked with probability $\frac12$ (`Maximum/Probability.lean`, `maximum_expectation_two` and `maximum_expectation_one`; `Maximum/Guarantee.lean`, `maximum_integral_top`), and the bound `maximum_branch_guarantee` (`Maximum/Score.lean`, lines 78–92).

## Sources

- [Pinned `OAI.MatroidProphet.maximum_branch_guarantee`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Maximum/Score.lean#L9-L92), with [the maximum rule](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Maximum/Basic.lean) and [its rounded, masked form](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/BranchMix.lean#L67-L71). [Kernel-check receipt, `MatroidSecretary`](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf), §3.1, the maximum rule and inequality (3.3), p. 6. The manuscript is a preprint.
