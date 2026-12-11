# Dense point sets admit a fixed-proportion saving in plane partitions

Fix a real $\alpha\geq 2^{1/2}3^{1/4}\pi^{-1/2}$. There is a constant $0<c(\alpha)<1$ such that for every $n\geq2$ and every $\alpha$-dense set $P$ of $n$ planar points in general position, the edges of the complete geometric graph on $P$ can be partitioned into at most $c(\alpha)n$ plane subgraphs. Each part is a star or a plane union of two vertex-disjoint stars. The constant is independent of $n$ and $P$ and can be chosen with $1-c(\alpha)=\Omega(\alpha^{-12})$ as $\alpha\to\infty$.

## Remarks

Background, not part of the statement. Here "dense" refers to the spacing of the points, not to the edge density of a graph: the source's abstract (p. 9:1) explains that the ratio between the maximum and the minimum distances in $P$ is of the order of $\Theta(\sqrt n)$. Dumitrescu and Pach (GD 2024) answer the question of Bose, Hurtado, Rivera-Campo and Wood (their Problem 1) only "in the special case where the underlying point set P is dense" (abstract, p. 9:1), so this theorem does not answer that question for arbitrary point sets; they ask whether the dependency of $c(\alpha)$ on $\alpha$ can be improved or completely eliminated (§3, Remark E, p. 9:9).

## Depends on

- [Density of a finite planar point set](density-of-a-planar-point-set.md) and general position (no three collinear).
- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for the plane partition and the Euclidean drawing of its edges.

## Proof depends on

- [Few vertices on the convex hull of an integer-grid set](lattice-hull-vertex-bound.md), for the constant in the choice of the grid size (source, equations (3) and (8)).
- [Four rich cells with one point inside every transversal triangle](four-rich-cells-with-nested-transversals.md) (source, Lemma 10).
- [The four-cluster configuration admits a plane star-forest partition](four-cluster-plane-star-forests.md) (source, Lemma 7).
- [Extending a plane partition by stars preserves its saving](extend-plane-partition-by-stars.md) (source, Lemma 6 and the final argument, equation (10)).

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, Theorem 2, p. 9:2; Lemmas 6–10 and the final argument, pp. 9:3–9:7; abstract, p. 9:1, and §3, Remark E, p. 9:9 (scope).
