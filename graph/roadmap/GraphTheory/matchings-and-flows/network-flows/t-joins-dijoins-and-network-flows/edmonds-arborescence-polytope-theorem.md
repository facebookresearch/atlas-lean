# Edmonds' arborescence and branching polytope theorem

The convex hull of spanning $r$-arborescences of a finite directed graph is cut out by nonnegativity, unit in-degree at non-root vertices, and the $r$-cut constraints $x(\delta^{\mathrm{in}}(U)) \ge 1$, and both this system and the branching polytope system are totally dual integral.

Let $D = (V, A)$ be a finite directed graph and let $r \in V$.

1. (**Spanning $r$-arborescence polytope**) The convex hull of the incidence vectors of all spanning out-arborescences rooted at $r$ equals the set of all $x \in \mathbb{R}_{\ge 0}^A$ satisfying

$$
x(\delta^{\mathrm{in}}(v)) = 1 \; (v \in V \setminus \{r\}), \qquad x(\delta^{\mathrm{in}}(r)) = 0, \qquad x(\delta^{\mathrm{in}}(U)) \ge 1 \; (\emptyset \ne U \subseteq V \setminus \{r\}).
$$

Moreover, the dominant system $x \ge 0$, $x(\delta^{\mathrm{in}}(U)) \ge 1$ ($\emptyset \ne U \subseteq V \setminus \{r\}$) is totally dual integral (Fulkerson's optimum branching theorem).

2. (**Branching polytope**) A **branching** in $D$ is an acyclic arc subset $B \subseteq A$ in which every vertex has in-degree at most $1$. The convex hull of incidence vectors of all branchings of $D$ equals

$$
\bigl\{ x \in \mathbb{R}_{\ge 0}^A : x(\delta^{\mathrm{in}}(v)) \le 1 \; (v \in V),\; x(A[U]) \le |U| - 1 \; (\emptyset \ne U \subseteq V) \bigr\},
$$

and this inequality system is totally dual integral.

## Proof idea

For (1), total dual integrality of the $r$-cut covering system is proved directly by the primal–dual execution of the Chu–Liu/Edmonds weight-shifting algorithm (Fulkerson's optimum branching theorem), which produces an integral laminar family of $r$-cuts certifying minimum-cost optimality for every nonnegative integer cost vector $c \in \mathbb{Z}_{\ge 0}^A$. Applying the Edmonds–Giles theorem yields integrality of the $r$-arborescence polytope. Part (2) follows either from the same primal–dual branching algorithm or by viewing branchings as common independent sets of the graphic matroid of the underlying undirected graph and the partition matroid of in-degrees $\le 1$, where Edmonds' matroid intersection polytope gives the exact TDI description.

## Depends on

- [Spanning out-arborescences as rooted trees](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/optimum-arborescences-and-branchings/is-branching-some-iff-is-rooted-tree.md)
- [Totally dual integral system](../../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/is-tdi.md)

## Proof depends on

- [Correctness and optimality of Chu-Liu/Edmonds](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/optimum-arborescences-and-branchings/chu-liu-edmonds-correctness.md)
- [Edmonds–Giles theorem](../../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/extreme-points-integral-of-is-tdi.md)

## Sources

- J. Edmonds, "Optimum branchings", *Journal of Research of the National Bureau of Standards* 71B (1967), 233–240, <https://doi.org/10.6028/jres.071B.032>
- D. R. Fulkerson, "Packing rooted directed cuts in a weighted directed graph", *Mathematical Programming* 6 (1974), 1–13, <https://doi.org/10.1007/BF01580218>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. B, Algorithms and Combinatorics 24, Springer, 2003, §52.1 Theorem 52.1 and §52.2 Theorem 52.5, <https://link.springer.com/book/9783540443896>
