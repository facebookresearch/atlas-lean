# Seymour's T-join and T-cut packing theorem

Whenever a finite undirected graph carries nonnegative integer edge weights such that every cycle has even total weight (in particular, every unweighted bipartite graph), the minimum weight of a $T$-join equals the maximum size of a $w$-packing of $T$-cuts, and for arbitrary weights the same equality holds half-integrally.

Let $G = (V, E)$ be a finite undirected graph, let $T \subseteq V$ have even intersection with every connected component of $G$, and let $w : E \to \mathbb{Z}_{\ge 0}$ be nonnegative integer edge weights.

1. (**Seymour's theorem for even-cycle weights**) Suppose that every cycle $C$ of $G$ has even total weight $w(E(C)) \in 2\mathbb{Z}$ (in particular, this holds when $G$ is bipartite and $w \equiv 1$). Then the minimum $w$-weight of a $T$-join equals the maximum size of a collection (with multiplicities) of $T$-cuts such that each edge $e \in E$ belongs to at most $w(e)$ cuts in the collection:

$$
\min \{ w(J) : J \text{ is a } T\text{-join} \} = \max \left\{ \sum_U y_U : y_U \in \mathbb{Z}_{\ge 0},\; \sum_{U : e \in \delta(U)} y_U \le w(e) \; (\forall e \in E) \right\},
$$

where the sum ranges over all $T$-odd vertex subsets $U \subseteq V$. In particular, in every unweighted bipartite graph ($w \equiv 1$), the minimum cardinality of a $T$-join equals the maximum number of pairwise edge-disjoint $T$-cuts.

2. (**Lovász's half-integral packing theorem**) For an arbitrary finite graph $G$ and arbitrary weights $w : E \to \mathbb{Z}_{\ge 0}$, the minimum weight of a $T$-join equals half the maximum number of $T$-cuts covering each edge $e$ at most $2 w(e)$ times.

The even-cycle-weight hypothesis in (1) is necessary even on bipartite graphs: subdividing every edge of $K_4$ into one edge of weight $1$ and one edge of weight $0$ yields a bipartite graph (with $T$ equal to the four original vertices) having minimum $T$-join weight $2$ but maximum integral $T$-cut packing $1$, showing that the $T$-cut dominant system is not totally dual integral on general bipartite graphs.

## Proof idea

Part (2) follows immediately from (1) by replacing each edge $e$ of weight $w(e)$ with a two-edge path whose halves both have weight $w(e)$ (making every cycle weight even, in fact a multiple of $2$); pulling back the resulting integral $T$-cut packing covers each original edge at most $2 w(e)$ times. Part (1) is proved by induction on $|V| + w(E)$ (Seymour 1981): by the Edmonds–Johnson theorem on the $T$-join dominant and LP duality, the LP optimum equals the minimum $T$-join weight; uncrossing laminarizes a fractional optimal $T$-cut packing, and the even-cycle-weight parity invariant ensures that contracting zero-weight edges or peeling off an integer cut preserves the even-cycle-weight property until an integral packing is obtained.

## Depends on

- [T-joins and the T-join dominant polyhedron](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/part-01/t-join-dominant.md)
- [Every T-join meets every T-cut in an odd number of edges](t-join-and-t-cut.md)

## Proof depends on

- [Edmonds-Johnson theorem: a minimum T-join costs the minimum of the T-join dominant](../../../ComputerScience/algorithm-design-and-optimization/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/part-01/edmonds-johnson-t-join-dominant.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)

## Sources

- P. D. Seymour, "On odd cuts and plane multicommodity flows", *Proceedings of the London Mathematical Society* (3) 42(1) (1981), 178–192, <https://doi.org/10.1112/plms/s3-42.1.178>
- L. Lovász, "2-matchings and 2-covers of hypergraphs", *Acta Mathematica Academiae Scientiarum Hungaricae* 26 (1975), 433–444.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Algorithms and Combinatorics 24, Springer, 2003, Ch. 29 (§29.11), <https://link.springer.com/book/9783540443896>
