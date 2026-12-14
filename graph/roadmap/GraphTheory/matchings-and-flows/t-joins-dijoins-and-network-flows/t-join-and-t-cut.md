# Every T-join meets every T-cut in an odd number of edges

Let $G = (V, E)$ be a loopless [edge-indexed multigraph](../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) with finitely many vertices and edges, and let $T \subseteq V$. A [$T$-join](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/is-tjoin.md) is a multiset $J$ of edges whose odd-degree vertices, degrees counted with multiplicity, are exactly the vertices of $T$, and a set $U \subseteq V$ is [$T$-odd](../../../ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/is-todd.md) when $|U \cap T|$ is odd. A **$T$-cut** is the edge cut $\delta(U) = \{ e \in E : |e \cap U| = 1 \}$ of a $T$-odd set $U$.

1. For every $T$-join $J$ and every $T$-cut $\delta(U)$, the number of edges of $J$ in $\delta(U)$, counted with multiplicity, is odd; in particular it is at least $1$.
2. A $T$-join exists if and only if $|T \cap V(K)|$ is even for every connected component $K$ of $G$.

## Sources

- J. Edmonds and E. L. Johnson, "Matching, Euler tours and the Chinese postman", *Mathematical Programming* 5 (1973), 88–124, <https://doi.org/10.1007/BF01580113>
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, §29.1, pp. 475–477, <https://link.springer.com/book/9783540443896>
- A. Frank, A. Sebő and É. Tardos, *Covering directed and odd cuts*, p. 100, <https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mpstudy84covering.pdf#page=2>, for item 1 for edge-set joins in connected graphs with $|T|$ even. Here the graph need not be connected, and crossings count edge occurrences with multiplicity.
- N. Kita, *Parity Factors I: General Kotzig-Lovász Decomposition for Grafts*, §2, Fact 2.1, pp. 3–4, <https://arxiv.org/pdf/1712.01920v1#page=3>, for item 2 for edge sets.
