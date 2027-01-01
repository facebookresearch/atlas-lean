# Vector set of a mean-payoff automaton expression

The vector set of an expression read with LimInfAvg is the union, taken over the reachable strongly connected components of its synchronized product, of the coordinatewise minima of finite sets of points of the convex hulls of their cycle vectors.

**Theorem.** Let $E$ be a [mean-payoff automaton expression](mean-payoff-automaton-expression.md) all of whose automata are read with $\mathrm{LimInfAvg}$. A *strongly connected component* of its [synchronized product](synchronized-product-of-an-expression.md) $A_E$ is a maximal set of states of $A_E$ any two of which are joined by paths of $A_E$ in both directions. Let $Z$ be the set of the strongly connected components of $A_E$ that are reachable from its initial state. Then

$$
V_E = \bigcup_{C \in Z} F_{\min}(\operatorname{conv}(S_C)),
$$

where $V_E$ is the vector set of $E$ and $\operatorname{conv}$ is the [convex hull](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md).

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)
- [Synchronized product and vector set of a mean-payoff automaton expression](synchronized-product-of-an-expression.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Proof depends on

- [Vector set of an expression with a strongly connected product](vector-set-of-a-strongly-connected-product.md)
- [Score deterministic](../score-deterministic.md)
- [Prefix independence of the lower mean payoff](../../quantitative-games/mean-payoff-inf-shift.md)

## Expansion

A good expansion adds pages for: the run of $A_E$ on a word stays in one strongly connected component from some position on; and the vector set of the words whose runs stay in one reachable strongly connected component after a finite prefix, the analogue for one component of [the strongly connected case](vector-set-of-a-strongly-connected-product.md).

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the proofs of Lemmas 1 and 2 (Appendix A, pp. 17–20); cf. Theorem 1 (§3, pp. 7–8). <https://arxiv.org/abs/1006.1492v1>
