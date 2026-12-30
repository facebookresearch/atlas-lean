# Vector set of an expression with a strongly connected product

When the synchronized product of an expression read with LimInfAvg is strongly connected, the vector set of the expression consists of the coordinatewise minima of finite sets of points of the convex hull of its cycle vectors.

**Theorem.** Let $E$ be a [mean-payoff automaton expression](mean-payoff-automaton-expression.md) all of whose automata are read with $\mathrm{LimInfAvg}$, and assume that its [synchronized product](synchronized-product-of-an-expression.md) $A_E$ is strongly connected. Then $V_E = F_{\min}(\operatorname{conv}(S_E))$, where $V_E$ is the vector set of $E$ and $\operatorname{conv}$ is the [convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md).

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)
- [Synchronized product and vector set of a mean-payoff automaton expression](synchronized-product-of-an-expression.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Lasso words are dense in the convex hull of the cycle vectors](lasso-word-vectors-are-dense-in-the-cycle-hull.md)
- [Score deterministic](../score-deterministic.md)
- [Prefix independence of the lower mean payoff](../../quantitative-games/mean-payoff-inf-shift.md)
- [Compactness of finite convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)

## Expansion

A good expansion adds a page for: the lower mean payoff of an ultimately periodic sequence is the mean of its period.

## Remarks

The source's claims beyond the statement above. The vector set can be strictly larger than the convex hull of the cycle vectors. For $E = \max(A_1, A_2)$ with one-state automata over $\{a, b\}$ read with $\mathrm{LimInfAvg}$, where $A_1$ gives the letter $a$ weight $1$ and the letter $b$ weight $0$ and $A_2$ does the reverse, $\operatorname{conv}(S_E)$ is the segment from $(1, 0)$ to $(0, 1)$, while $V_E$ is the triangle with vertices $(0, 0)$, $(1, 0)$ and $(0, 1)$ (Example 1 and Figure 1, p. 7).

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: Lemma 2 (§3, p. 7), with its proof in Appendix A (pp. 18–20); Example 1 and Figure 1 (§3, p. 7). <https://arxiv.org/abs/1006.1492v1>
