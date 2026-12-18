# Edmonds–Johnson T-join polytope theorem

Let $G = (V, E)$ be a finite undirected graph and let $T \subseteq V$ have even intersection with every connected component of $G$. Let $P_T(G) \subseteq \mathbb{R}^E$ be the convex hull of the incidence vectors $\chi^J$ of the $T$-joins $J \subseteq E$ that are edge sets. Then $P_T(G)$ is the set of all $x \in [0, 1]^E$ satisfying

$$
x(F) - x(\delta(U) \setminus F) \le |F| - 1
$$

for all $U \subseteq V$ and $F \subseteq \delta(U)$ such that $|U \cap T| + |F|$ is odd.

The description of the $T$-join dominant, $P_T(G) + \mathbb{R}_{\ge 0}^E = \{ x \in \mathbb{R}_{\ge 0}^E : x(\delta(U)) \ge 1 \text{ for every } T\text{-cut } \delta(U) \}$, is the linked Edmonds–Johnson theorem on the $T$-join dominant.

## Proof idea

Deduce the polytope from the dominant: for any real objective $c \in \mathbb{R}^E$, let $E_- = \{ e \in E : c_e < 0 \}$ and substitute $x'_e = 1 - x_e$ on $E_-$ and $x'_e = x_e$ on $E \setminus E_-$. Under this bijection between $T$-joins and $(T \triangle \operatorname{Odd}(E_-))$-joins, minimizing $c^\top x$ over $P_T(G)$ becomes minimizing $|c|^\top x'$ over the dominant of $(T \triangle \operatorname{Odd}(E_-))$-joins, and pulling back the $T'$-cut inequalities $x'(\delta(U)) \ge 1$ yields exactly $x(F) - x(\delta(U) \setminus F) \le |F| - 1$ with $F = \delta(U) \cap E_-$.

## Depends on

- [Every T-join meets every T-cut in an odd number of edges](t-join-and-t-cut.md)

## Proof depends on

- [Edmonds-Johnson theorem: a minimum T-join costs the minimum of the T-join dominant](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/part-01/edmonds-johnson-t-join-dominant.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, Theorem 3.2, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.2, Theorems 29.1 and 29.2, <https://link.springer.com/book/9783540443896>
