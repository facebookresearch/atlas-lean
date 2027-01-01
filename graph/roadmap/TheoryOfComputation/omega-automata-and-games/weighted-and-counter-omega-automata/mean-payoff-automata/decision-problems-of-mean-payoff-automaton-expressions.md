# Quantitative decision problems of mean-payoff automaton expressions are decidable

The threshold questions about one mean-payoff automaton expression and the comparisons of two such expressions have algorithms, and the distance between two expressions is a rational number that can be computed.

Weights and thresholds are rational numbers, given as pairs of integers written in binary.

**Theorem.** Each of the following problems is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), given [mean-payoff automaton expressions](mean-payoff-automaton-expression.md) $E$ and $F$ over $\Sigma$ and a rational $\nu$: whether $\nu \le L_E(w)$ for some $w \in \Sigma^\omega$ (quantitative emptiness, [Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md)), whether $\nu \le L_E(w)$ for every $w$ (quantitative universality, [Universal At](quantitative-universality-at-a-threshold.md)), whether $L_E(w) \le L_F(w)$ for every $w$ (quantitative inclusion) and whether $L_E(w) = L_F(w)$ for every $w$ (quantitative equivalence). When $\Sigma$ is nonempty, the distance $\sup_{w \in \Sigma^\omega} |L_E(w) - L_F(w)|$ is a rational number and can be computed exactly.

## Depends on

- [Mean-payoff automaton expression](mean-payoff-automaton-expression.md)
- [Threshold Nonempty At Least](quantitative-nonemptiness-at-a-threshold.md)
- [Universal At](quantitative-universality-at-a-threshold.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Vector set of a mean-payoff automaton expression](vector-set-of-a-mean-payoff-automaton-expression.md) (the vector set as a finite union)
- [Strongly connected components algorithm](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/components.md) (the components of the union)
- [The computed components form the SCC partition](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/components-is-sccpartition.md) (the computed components are the strongly connected components)
- [Depth-first search discovers exactly the reachable vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/depth-first-search/mem-preorder-iff-reachable.md) (the components reachable from the initial state)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md) (each convex hull as an intersection of half-spaces)
- [Coordinatewise minima as an intersection of Minkowski differences with orthant faces](coordinatewise-minima-as-an-intersection-of-minkowski-differences.md) (each part of the union as a polyhedron)
- [Fourier–Motzkin elimination](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/fourier-motzkin-elimination.md) (linear images of polyhedra)
- [Negation of a mean-payoff automaton expression](negation-of-a-mean-payoff-automaton-expression.md) (automata read with $\mathrm{LimSupAvg}$, inclusion and the distance)

## Remarks

The source's claims beyond the statement above. The source bounds the running time of these algorithms [by a quadruple exponential](mean-payoff-automaton-expression-problems-in-4exptime.md). It also shows that the expressive power of expressions is incomparable with that of nondeterministic automata and with that of alternating ones (Theorem 6) and studies their cut-point languages (Theorem 7) (§6, pp. 14–15). In contrast, for nondeterministic mean-payoff automata [universality, inclusion and equivalence are undecidable](quantitative-universality-of-nondeterministic-mean-payoff-automata.md) (Theorem 5, pp. 13–14).

## Sources

- K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-payoff automaton expressions*, in *CONCUR 2010 – Concurrency Theory*, Lecture Notes in Computer Science 6269, pp. 269–283, 2010, doi:10.1007/978-3-642-15375-4_19 (not read; unverified), read as arXiv:1006.1492v1, whose page numbers are used: the decision problems and the distance (§2, p. 5); the value set of an expression through min-, max- and sum-projections of its vector set, the decision procedures and the distance (§5, p. 12); Theorems 6 and 7 (§6, pp. 14–15). <https://arxiv.org/abs/1006.1492v1>
