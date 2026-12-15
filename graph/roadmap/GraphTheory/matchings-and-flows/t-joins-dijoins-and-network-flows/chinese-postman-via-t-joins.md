# Chinese postman problem via minimum-weight T-joins

In a connected undirected graph with nonnegative edge lengths, the minimum length of a closed walk traversing every edge at least once equals the total edge weight plus the minimum weight of an $\operatorname{Odd}(G)$-join, which reduces to a minimum-weight perfect matching on the odd-degree vertices.

Let $G = (V, E)$ be a finite connected undirected graph with nonnegative edge lengths $w : E \to \mathbb{R}_{\ge 0}$, and let $T = \operatorname{Odd}(G) = \{ v \in V : \deg_G(v) \text{ is odd} \}$.

1. (**Reduction to minimum-weight $T$-join**) A closed walk traversing every edge $e \in E$ at least once with multiplicity $1 + m_e$ ($m_e \in \mathbb{Z}_{\ge 0}$) exists if and only if the multiset of extra copies makes every vertex degree even; when $w \ge 0$, an optimal multiplicity vector can be chosen to satisfy $m_e \in \{0, 1\}$ and corresponds to a $T$-join $J \subseteq E$. Consequently,

$$
\min \{ w(W) : W \text{ a closed walk covering } E \} = w(E) + \min \{ w(J) : J \text{ a } T\text{-join in } G \}.
$$

2. (**Reduction of minimum-weight $T$-join to perfect matching**) For any $T \subseteq V$ with $|T|$ even (and $w \ge 0$), every inclusion-minimal $T$-join decomposes into $|T|/2$ edge-disjoint paths pairing the vertices of $T$. Letting $K_T$ be the complete graph on $T$ with edge weights $d_w(u, v)$ equal to the shortest-path distance in $(G, w)$, the minimum weight of a $T$-join in $(G, w)$ equals the minimum weight of a perfect matching in $(K_T, d_w)$, and taking the symmetric difference of the corresponding shortest paths recovers an optimal $T$-join in polynomial time.

## Proof idea

By Euler's theorem for connected multigraphs, doubling each edge in a $T$-join $J$ yields a connected multigraph whose vertices all have even degree, hence an Eulerian circuit of length $w(E) + w(J)$. Conversely, in any shortest closed covering walk, deleting any pair of extra copies of the same edge preserves parity and connectedness without increasing length (since $w \ge 0$), leaving a $T$-join $J$ of extra edges. For (2), the symmetric difference of shortest paths for any perfect matching on $K_T$ is a $T$-join of weight at most the matching weight (since $w \ge 0$ and dropping repeated edges only lowers weight); conversely, any $T$-join decomposes into $|T|/2$ paths between paired vertices of $T$ plus cycles of nonnegative weight, giving a perfect matching of weight at most $w(J)$.

## Depends on

- [T-joins and the T-join dominant polyhedron](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/part-02/t-join-dominant.md)
- [Euler circuits in connected even graphs](../../paths-cycles-connectivity/eulerian-circuits/exists-is-eulerian.md)

## Proof depends on

- [T-joins and the T-join dominant polyhedron](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/part-02/t-join-dominant.md)
- [Euler circuits in connected even graphs](../../paths-cycles-connectivity/eulerian-circuits/exists-is-eulerian.md)
- [Cunningham–Marsh total dual integrality of the matching system](../tutte-berge-blossom-and-b-matchings/cunningham-marsh-tdi-matching-system.md)

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, §2–3, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1 and §29.5, <https://link.springer.com/book/9783540443896>
