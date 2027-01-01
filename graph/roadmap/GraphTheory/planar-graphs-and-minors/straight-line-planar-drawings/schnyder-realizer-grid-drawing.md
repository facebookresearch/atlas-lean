# Schnyder's realizer theorem: linear-time planar grid drawings on an $(n - 2) \times (n - 2)$ grid

Every simple planar graph on $n \ge 3$ vertices admits a crossing-free straight-line embedding on an $(n - 2) \times (n - 2)$ integer grid, computable in linear time via a decomposition of the interior edges of a triangulated extension into three trees (a Schnyder wood).

**Theorem (Schnyder, 1990).** Let $G = (V, E)$ be a simple planar graph on $n \ge 3$ vertices, extended to a plane triangulation $G'$ on the same vertex set with outer triangle $(v_1, v_2, v_3)$ (any straight-line planar drawing of $G'$ restricts to one of $G$).

1. (**Existence of a Schnyder realizer**) $G'$ admits a *Schnyder realizer*: a partition and orientation of all interior edges of $G'$ into three directed trees $T_1, T_2, T_3$ rooted at $v_1, v_2, v_3$ respectively (each $T_i$ spanning all interior vertices together with its root $v_i$), such that at every interior vertex $v$ the incident edges appear in clockwise order: outgoing in $T_1$, incoming in $T_3$, outgoing in $T_2$, incoming in $T_1$, outgoing in $T_3$, incoming in $T_2$.
2. (**Grid embedding**) For each interior vertex $v$, let $R_i(v)$ be the closed region bounded by the tree paths $P_{i+1}(v)$ and $P_{i+2}(v)$ (indices modulo $3$) and the outer edge opposite $v_i$, and let $v_i(v)$ count the vertices in $R_i(v)$ excluding those on $P_{i-1}(v)$ (so $v_1(v) + v_2(v) + v_3(v) = n - 1$ and $v_i(v) \in \{1, \dots, n - 3\}$). Placing each interior vertex $v$ at the unshifted vertex-count coordinates $(v_1(v), v_2(v)) \in \{1, \dots, n - 3\}^2$ and the outer vertices at $v_1 = (n - 2, 1)$, $v_2 = (0, n - 2)$, and $v_3 = (1, 0)$ yields a crossing-free straight-line planar drawing of $G'$ (and hence $G$) on the integer grid $\{0, 1, \dots, n - 2\}^2$, computable in $O(n)$ time.

## Depends on

- [Straight-line planar graph](is-planar.md)

## Proof depends on

- [Edge and face bounds for planar graphs](../edge-and-face-bounds-for-planar-graphs.md)

## Expansion

Add a planned prerequisite page separating Schnyder realizer existence (item 1) from the grid-embedding theorem (item 2). Formalize plane triangulations, simplicity-preserving edge contractions (finding a contractible interior edge incident to $v_1$ whose endpoints have exactly two common neighbors), and Schnyder realizers $(T_1, T_2, T_3)$. Prove: (1) existence of a Schnyder realizer by induction on $n$ via canonical ordering / edge contraction in $O(n)$ time; (2) region disjointness (the three directed tree paths $P_1(v), P_2(v), P_3(v)$ from any interior vertex $v$ are internally vertex-disjoint and partition the triangulation into $R_1(v), R_2(v), R_3(v)$); and (3) the barycentric representation criterion showing that placing interior vertices at $(v_1(v), v_2(v))$ and outer vertices at $(n - 2, 1), (0, n - 2), (1, 0)$ maps every interior triangle to a positively oriented non-degenerate triangle on $\{0, \dots, n - 2\}^2$.

## Sources

- W. Schnyder, "Embedding planar graphs on the grid", *Proceedings of the 1st Annual ACM–SIAM Symposium on Discrete Algorithms (SODA 1990)*, 138–148, Section 2 and Section 4.
