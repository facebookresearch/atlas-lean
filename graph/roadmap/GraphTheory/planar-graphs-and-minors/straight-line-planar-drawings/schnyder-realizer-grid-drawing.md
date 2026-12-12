# Schnyder's realizer theorem: linear-time planar grid drawings on an (n − 2) × (n − 2) grid

Every $n$-vertex planar graph admits a crossing-free straight-line embedding on an $(n - 2) \times (n - 2)$ integer grid, computable in linear time via a decomposition of its interior edges into three spanning trees (a Schnyder wood).

**Theorem (Schnyder, 1990).** Let $G = (V, E)$ be a simple planar graph on $n \ge 3$ vertices.

1. (**Existence of a Schnyder wood / realizer**) Every plane triangulation on $n \ge 3$ vertices with outer triangle $(v_1, v_2, v_3)$ admits a *Schnyder realizer*: a partition and orientation of all interior edges into three directed spanning trees $T_1, T_2, T_3$ rooted at $v_1, v_2, v_3$ respectively, such that at every interior vertex $v$ the incident edges appear in clockwise order: outgoing in $T_1$, incoming in $T_3$, outgoing in $T_2$, incoming in $T_1$, outgoing in $T_3$, incoming in $T_2$.
2. (**Grid embedding**) For each vertex $v$, let $R_i(v)$ be the region bounded by the tree paths $P_{i+1}(v)$ and $P_{i+2}(v)$ (indices modulo $3$) and the outer edge opposite $v_i$. Assigning each vertex $v$ its vertex-count barycentric coordinates $(v_1(v) - 1, v_2(v) - 1)$ (where $v_i(v)$ counts the vertices in $R_i(v)$ excluding those on $P_{i-1}(v)$) yields a crossing-free straight-line planar drawing of $G$ on the integer grid $\{0, 1, \dots, n - 2\}^2$ computable in $O(n)$ time (while face-count coordinates yield a $(2n - 5) \times (2n - 5)$ grid drawing).

## Depends on

- [Straight-line planar graph](is-planar.md)

## Proof depends on

- [Edge and face bounds for planar graphs](../edge-and-face-bounds-for-planar-graphs.md)

## Expansion

Formalize plane triangulations, edge contractions preserving simplicity (finding a contractible interior edge incident to the outer vertex $v_1$ whose endpoints have exactly two common neighbors), and Schnyder realizers $(T_1, T_2, T_3)$. Prove: (1) existence of a Schnyder realizer by induction on $n$ via canonical ordering / edge contraction in $O(n)$ time; (2) the region-disjointness property (the three directed tree paths $P_1(v), P_2(v), P_3(v)$ from any interior vertex $v$ are internally vertex-disjoint and partition the triangulation into three regions $R_1(v), R_2(v), R_3(v)$); and (3) the barycentric representation criterion showing that the vertex-count coordinates $(v_1(v) - 1, v_2(v) - 1)$ map every interior triangle to a positively oriented non-degenerate triangle on the $(n - 2) \times (n - 2)$ integer grid.

## Sources

- W. Schnyder, "Embedding planar graphs on the grid", *Proceedings of the 1st Annual ACM–SIAM Symposium on Discrete Algorithms (SODA 1990)*, 138–148.
