# Main branch of hidden-vector matroid selection

When no single label carries much of the rounded optimum, the main hidden-vector rule, which assigns eligible arrivals to layers of nested flats built from observed weights, earns against the worst arrival order a fixed positive fraction of the rounded optimum in expectation over its masks.

This node covers the main branch used to prove [hidden-vector matroid selection against worst order](hidden-vector-matroid-selection.md). Let $M$ be a [matroid](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md) whose ground set is all of $[n]$, let $w \in [0, \infty)^n$, and fix the constants

$$
B = 2^{32}, \qquad \kappa = 2^{100}, \qquad t = 2^{-140}, \qquad \gamma = 2^{-16}.
$$

Let $u_e = B^{\lfloor \log_B w_e \rfloor}$ if $w_e > 0$ and $u_e = 0$ if $w_e = 0$, as in [geometric rounding](geometric-rounding-matroid-optimum.md), let $W = \mathrm{OPT}_M(u)$ be the [offline optimum](offline-optimum.md) of the rounded weights, and let $m^*$ be the largest $u_e$ over the nonloops $e$ of $M$, or $0$ if there is none.

The **main rule** is a [hidden-vector rule](hidden-rule.md) built from four masks $H, D, C, T \subseteq [n]$, each containing every label independently with probability $\frac12$, $\frac14$, $t$ and $t$ respectively, and an independent fair parity bit. It observes the weights on $H \cup D \cup C$ and never accepts those labels; membership in $T$ reveals nothing. From $H$ it forms the candidates, the labels outside $H$ with $u_e > 0$ not spanned by the labels of $H$ of higher priority; from $D$ it lists groups of candidates of equal rounded weight and builds density expansions and nested flat paths, with guards from $C$; an arriving eligible label of $T$ is assigned to a layer of the path of its group and accepted when it is independent over that layer's base and the labels already accepted in the layer. The node's results are:

1. every [accepted set](accepted-through-2.md) of the main rule is independent in $M$, for every seed, every $w \ge 0$, every arrival order and every prefix, and its decisions are measurable functions of the information a [hidden-vector rule](hidden-rule.md) may use;
2. if $m^* \le W/(8\kappa)$, then

    $$
    \mathbb{E}\Big[\min_\pi \sum_{e \in A_{\mathrm{main}}(\pi)} u_e\Big] \ \ge\ \frac{t\gamma}{16\kappa}\, W,
    $$

    where $A_{\mathrm{main}}(\pi)$ is the set the main rule accepts under the arrival order $\pi$, the minimum runs over all arrival orders, and the expectation is over the four masks and the parity bit.

## Depends on

- [Matroids](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md)
- [Hidden Rule](hidden-rule.md)
- [Accepted Through](accepted-through-2.md)
- [Arrival Order](arrival-order.md)
- [Offline Optimum](offline-optimum.md)

## Proof depends on

None.

## Expansion

Specify the masks and the feasible core independently of the weight vector, then prove the weighted lower bound by decomposing the offline optimum into the weight groups that the allocation rule uses. Keep the observed labels excluded, and do not average the adversarial order as if it were uniform: the minimum over orders is taken for each realization of the coins before any expectation. A good expansion adds definition pages for the main rule (§§3.2–3.5) and theorem pages for the source's lemmas, each with its locator in the pinned formal proof:

1. **Construction and feasibility** (§3): Lemma 3.1 (candidate mass, p. 6, `Assigned.filter`), Lemma 3.2 (density expansion, p. 7, `Assigned.density`), Lemma 3.3 (path properties, p. 8, `Assigned.paths`), Lemma 3.4 (feasibility and measurability, p. 9; `MainAlgorithm.hidden_feasible`, `Algorithm/Feasible.lean`, lines 77–88) and Lemma 3.5 (a generator budget for the entire path, p. 10, `Assigned.generators`).
2. **Reverse exposure and safe samples** (§4): Lemma 4.1 (disjoint-query certificates, p. 12) and Lemma 4.2 (exit mass, p. 13).
3. **From safe samples to unobserved rank** (§5): Lemma 5.1 (sample-to-rank transfer, p. 15), Lemma 5.2 (marked pivots, p. 16) and Lemma 5.3 (a uniform family of residuals, p. 17).
4. **Rank and payoff for every arrival order** (§6): Lemma 6.1 (order-uniform rank bound, p. 20), Lemma 6.2 (telescoping rank cost, p. 21), Lemma 6.3 (independent test thinning, p. 22), and the weighted sum (6.9)–(6.13) of §6.4, pp. 22–23, which is `main_branch_guarantee_small` (`Main.lean`, lines 11–31).

The named contracts `Assigned.filter`, `density`, `paths` and `generators` carry the source's lemma labels in their docstrings (`Contracts.lean`, lines 55–71); the other contracts in that file (lines 73–146) package the remaining steps.

## Sources

- [Pinned `OAI.MatroidProphet.main_branch_guarantee_small`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Main.lean#L11-L31), for [the main rule](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Algorithm/Rule.lean#L10-L90) with [its feasibility](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Algorithm/Feasible.lean#L77-L88), [its worst-order rounded reward](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Algorithm/Worst.lean#L32-L36), [its expected payoff](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/CompletePayoff.lean#L11-L15) and [the constants](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Constants.lean#L11-L15); [the named source contracts](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidSecretary/Contracts.lean#L55-L146). [Kernel-check receipt, `MatroidSecretary`](https://github.com/carlostoledo1891/cert-machine/blob/3865dd2fbba2f8891b35795e980e05fb79b314fb/corpus/openai-math/kernel-runs/38051470892/MatroidSecretary.json).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf): the constants (3.1), p. 5; §§3.2–3.6, pp. 6–10; §§4–6, pp. 10–23, with the main-branch bound (6.13), p. 23. The manuscript is a preprint.
