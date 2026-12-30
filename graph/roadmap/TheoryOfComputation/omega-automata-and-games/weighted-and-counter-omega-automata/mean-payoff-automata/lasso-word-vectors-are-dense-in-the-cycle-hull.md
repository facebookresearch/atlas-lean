# Lasso words are dense in the convex hull of the cycle vectors

When the synchronized product of an expression is strongly connected, the vectors of values of lasso words lie densely in the convex hull spanned by the mean weight vectors of its simple cycles.

**Theorem.** Let $E$ be a [mean-payoff automaton expression](mean-payoff-automaton-expression.md) all of whose automata $A_1, \dots, A_n$ are read with $\mathrm{LimInfAvg}$, and assume that its [synchronized product](synchronized-product-of-an-expression.md) $A_E$ is strongly connected. Then the [convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md) of $S_E$ is the closure in $\mathbb R^n$ of the set of the vectors $(L_{A_1}(w), \dots, L_{A_n}(w))$ over the lasso words $w$.

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)
- [Synchronized product and vector set of a mean-payoff automaton expression](synchronized-product-of-an-expression.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Score deterministic](../score-deterministic.md)
- [Prefix independence of the lower mean payoff](../../quantitative-games/mean-payoff-inf-shift.md)
- [Compactness of finite convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)

## Expansion

A good expansion adds pages for: the lower mean payoff of an ultimately periodic sequence is the mean of its period; and the transitions of a cycle of a finite graph, counted with multiplicity, split into simple cycles.

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: Lemma 1 (§3, p. 7), with its proof in Appendix A (pp. 17–18). The statement of Lemma 1 writes $L_E(w)$ where its proof shows that the vector $(L_{A_1}(w), \dots, L_{A_n}(w))$ is meant. <https://arxiv.org/abs/1006.1492v1>
