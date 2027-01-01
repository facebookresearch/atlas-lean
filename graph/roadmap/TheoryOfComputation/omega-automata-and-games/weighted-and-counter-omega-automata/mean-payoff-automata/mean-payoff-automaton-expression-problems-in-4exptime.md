# Quantitative problems of mean-payoff automaton expressions in quadruple exponential time

The quantitative decision problems and the distance for mean-payoff automaton expressions can be solved in quadruply exponential time.

Weights and thresholds are rational numbers, given as pairs of integers written in binary, and the size of an input is its length written this way.

**Theorem.** There are a polynomial $p$ and algorithms that, on inputs of size $m$, run in time at most $2^{2^{2^{2^{p(m)}}}}$ and, given [mean-payoff automaton expressions](mean-payoff-automaton-expression.md) $E$ and $F$ over $\Sigma$ and a rational $\nu$, decide whether $\nu \le L_E(w)$ for some $w \in \Sigma^\omega$, whether $\nu \le L_E(w)$ for every $w$, whether $L_E(w) \le L_F(w)$ for every $w$ and whether $L_E(w) = L_F(w)$ for every $w$, and, when $\Sigma$ is nonempty, compute $\sup_{w \in \Sigma^\omega} |L_E(w) - L_F(w)|$.

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)

## Proof depends on

- [Vector set of a mean-payoff automaton expression](vector-set-of-a-mean-payoff-automaton-expression.md)
- [The computed components form the SCC partition](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/components-is-sccpartition.md)
- [Depth-first search discovers exactly the reachable vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/depth-first-search/mem-preorder-iff-reachable.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)
- [Coordinatewise minima as an intersection of Minkowski differences with orthant faces](coordinatewise-minima-as-an-intersection-of-minkowski-differences.md)
- [Fourier–Motzkin elimination](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/fourier-motzkin-elimination.md)
- [Negation of a mean-payoff automaton expression](negation-of-a-mean-payoff-automaton-expression.md)

## Expansion

A good expansion adds pages for the size of the [synchronized product](synchronized-product-of-an-expression.md), the number of its simple cycles, the cost of computing $F_{\min}(\operatorname{conv}(S))$ for a finite set $S$ (Theorems 2 and 3, pp. 10–11), and the cost of the successive projections in the [decision procedures](decision-problems-of-mean-payoff-automaton-expressions.md).

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the complexity of the decision problems and of the distance, and Theorem 4 (§5, p. 13); Theorems 2 and 3 (§4, pp. 10–11). <https://arxiv.org/abs/1006.1492v1>
