# Main branch of hidden-vector matroid selection

When no single label carries much of the rounded optimum, the main hidden-vector rule, which assigns eligible arrivals to layers of nested flats built from observed weights, earns against the worst arrival order a fixed positive fraction of the rounded optimum in expectation over its masks.

This node covers the main branch used to prove [hidden-vector matroid selection against worst order](hidden-vector-matroid-selection.md). Let $n\in\mathbb N$, let $M$ be a [matroid](../../../Combinatorics/matroid-theory/representability-of-matroids/matroids-given-by-rank-functions.md) whose ground set is all of $[n]=\{0,\ldots,n-1\}$, let $w\in\mathbb R^n$, and fix the constants

$$
B = 2^{32}, \qquad \kappa = 2^{100}, \qquad t = 2^{-140}, \qquad \gamma = 2^{-16}.
$$

Let $u_e=B^{\lfloor\log_B w_e\rfloor}$ for $w_e>0$ and $u_e=0$ for $w_e\le0$, as in [geometric rounding](geometric-rounding-matroid-optimum.md). Write $W=\mathrm{OPT}_M(u)$ for the [offline optimum](offline-optimum.md) of the rounded weights and $m^*=\max(\{0\}\cup\{u_e:e\text{ is a nonloop of }M\})$.

Use the [hidden-vector rule](hidden-rule.md) `OAI.MatroidProphet.MainAlgorithm.hidden` at the pinned revision. Its four mutually independent masks $H,D,C,T\subseteq[n]$ include each label independently with probabilities $1/2,1/4,t,t$, respectively. The parity bit $p\in\{0,1\}$ is fair and independent of all the masks. The rule observes the weights on $H\cup D\cup C$ and excludes those labels from selection; membership in $T$ alone reveals no weight.

A candidate is a label outside $H$ with $u_e>0$ that is not in the matroid closure of the higher-priority labels in $H$. Priority compares decreasing rounded levels and breaks ties in favor of the smaller label. List, in order of increasing level, the groups of candidates of equal rounded level that meet $D$. For the $h$-th listed group ($1\le h\le m$), let $D_h,C_h$ be its intersections with $D,C$. With $k\in\mathbb Z$ denoting auxiliary time, start with $F_0(k)=\operatorname{cl}_M(\varnothing)$ for $k<0$ and $F_0(k)=[n]$ for $k\ge0$. The group's activation time is $a_h=-3h$. Its nominal flat $X_h(k)$ is $F_{h-1}(k)$ before activation and otherwise is the largest flat $Z\supseteq F_{h-1}(k)$ maximizing $|D_h\cap Z|-\kappa\,\operatorname{rank}_M(Z)$. Its guarded path is

$$
F_h(k)=\operatorname{cl}_M\bigl(X_h(k)\cup(C_h\cap X_h(k+1))\bigr).
$$

An arrival $e$ is eligible only if it is a candidate in a listed group $h$, lies outside $H\cup D\cup C$, and lies in $T$. For that group let $b$ be its nominal birth, the least $k\ge a_h$ with $e\in X_h(k)$. Eligibility also requires $b\ge a_h+2$, $b\equiv p\pmod 2$, and $e\notin F_m(b-2)$. Reject any ineligible arrival. Otherwise assign it to layer $b$, whose base is $F_m(b-2)$ on the **common final guarded path**, not the path of group $h$. Accept exactly when $e$ is outside the closure of that base together with all preceding arrivals assigned to layer $b$. If no group is listed, reject every arrival.

The node's results are:

1. If $w\ge0$ coordinatewise, every [accepted set](accepted-through-2.md) of the main rule is independent in $M$ for every seed, every arrival order and every prefix. Its decisions are measurable functions of the information a [hidden-vector rule](hidden-rule.md) may use.
2. For every real $w$, if $m^*\le W/(8\kappa)$, then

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
- Pinned rule details at the same revision: [the largest maximizing density expansion, lines 93–116](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Density/Basic.lean#L93-L116); [guarded and nominal paths and activation, lines 44–62](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Density/Guarded.lean#L44-L62); [nominal birth, lines 24–26](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Density/Birth.lean#L24-L26); [the prefix closure test, lines 18–28](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/LayerOnline.lean#L18-L28); [the accepted-set identity, lines 23–42](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Algorithm/Selection.lean#L23-L42); [the coin law, lines 46–52](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Seed.lean#L46-L52); and [rounding at nonpositive inputs, lines 16–23](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MatroidProphet/Rounding.lean#L16-L23).
- OpenAI, *One Sample Suffices for Matroid Prophet Inequalities against an Almighty Adversary*, [September 23, 2026 preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/One-Sample-Suffices-for-Matroid-Prophet-Inequalities-against-an-Almighty-Adversary-September-23-2026/final.pdf): the constants (3.1), p. 5; §§3.2–3.6, pp. 6–10; §§4–6, pp. 10–23, with the main-branch bound (6.13), p. 23. The manuscript is a preprint.
