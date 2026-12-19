# Egerváry's theorem on maximum-weight bipartite matchings

Let $G = (V, E)$ be a finite bipartite graph and $w : E \to \mathbb{R}$ edge weights, and let the weight of a matching $M$ be $w(M) = \sum_{e \in M} w(e)$. Then the maximum weight of a matching of $G$ equals the minimum of $\sum_{v \in V} y(v)$ over all $y : V \to \mathbb{R}_{\ge 0}$ with $y(u) + y(v) \ge w(e)$ for every edge $e = uv$. If $w$ takes integer values, this minimum is attained by an integer-valued $y$.

The empty matching counts, so both sides are at least $0$, and when $E = \emptyset$ both are $0$.

## Depends on

None.

## Proof depends on

- [Fractional matching polytope and Balinski's half-integrality theorem](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/fractional-matching-polytope-and-half-integrality.md): for bipartite $G$, the polytope $x \ge 0$, $\sum_{e \ni v} x_e \le 1$ is the matching polytope, so the maximum weight is a linear program.
- [Strong LP duality in mixed form](../../../Geometry/convex-geometry/linear-and-integer-optimization/mixed-form-duality/mixed-strong-duality.md): its dual is the minimum over $y$.

## Remarks

Other pages state these related results. [Kőnig's theorem for finite bipartite graphs](konig-matching-cover.md) is the case of unit weights, and [The Hungarian method for maximum-weight bipartite matching](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/weighted-bipartite-matching-and-assignment/hungarian-method-for-maximum-weight-bipartite-matching.md) computes a maximum-weight matching.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §3.6: Corollary 3.7a (pp. 51–52) and Corollary 3.7b with its proof by linear programming duality (p. 52) for the min–max relation; Theorem 3.8 and its proof (p. 53) for integer weights. The case $E = \emptyset$ is immediate.
- J. Egerváry, "Matrixok kombinatorius tulajdonságairól", *Matematikai és Fizikai Lapok* 38 (1931), 16–28 (not read; unverified): named by the source above as the origin of the weighted min–max relation (§3.6, p. 52).
