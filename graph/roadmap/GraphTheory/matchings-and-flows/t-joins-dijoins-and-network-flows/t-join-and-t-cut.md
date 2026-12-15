# Every T-join meets every T-cut in an odd number of edges

Let $G = (V, E)$ be a finite undirected graph and $T \subseteq V$, with $T$-joins (multisets of edges) and $T$-odd sets as on the linked page. A **$T$-cut** is an edge cut $\delta(U) = \{ e \in E : |e \cap U| = 1 \}$ of a $T$-odd set $U \subseteq V$, that is, one with $|U \cap T|$ odd.

1. For every $T$-join $J$ and every $T$-cut $\delta(U)$, the number of edges of $J$ in $\delta(U)$, counted with multiplicity, is odd; in particular it is at least $1$.
2. A $T$-join exists if and only if $|T \cap V(K)|$ is even for every connected component $K$ of $G$.

## Proof idea

For (1), summing the degrees $\deg_J(v)$ over $v \in U$ counts each edge of $J$ inside $U$ twice and each edge of $J$ in $\delta(U)$ once, and the sum is congruent to $|U \cap T| \equiv 1 \pmod 2$. For (2), a component $K$ with $|T \cap V(K)|$ odd is a $T$-odd set with $\delta(V(K)) = \emptyset$, so by (1) there is no $T$-join; conversely, pairing up the vertices of $T$ within each component and taking the symmetric difference of paths joining the pairs gives a $T$-join.

## Depends on

- [T-joins and the T-join dominant polyhedron](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/part-02/t-join-dominant.md)

## Proof depends on

- [Handshake lemma for edge-indexed multigraphs](../../paths-cycles-connectivity/eulerian-circuits/even-sum-degree.md)

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1, pp. 475–477, <https://link.springer.com/book/9783540443896>
