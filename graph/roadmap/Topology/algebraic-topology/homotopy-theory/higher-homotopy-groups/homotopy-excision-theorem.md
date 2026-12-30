# Homotopy excision theorem: for a CW complex X = A ∪ B of subcomplexes with A ∩ B = C nonempty and connected, if (A, C) is m-connected and (B, C) is n-connected, then π_i(A, C) → π_i(X, B) is an isomorphism for i < m + n and a surjection for i = m + n

Let $X$ be a CW complex that is the union of two subcomplexes $A$ and $B$ whose intersection $C = A \cap B$ is nonempty and connected, and fix a basepoint $x_0 \in C$. Let $m, n \ge 0$ be integers such that the pair $(A, C)$ is $m$-connected and the pair $(B, C)$ is $n$-connected. Then for $i \ge 1$ the map of relative homotopy groups $\pi_i(A, C, x_0) \to \pi_i(X, B, x_0)$ induced by the inclusion $(A, C) \hookrightarrow (X, B)$ is a bijection for $i < m + n$ (an isomorphism of groups when $i \ge 2$) and is surjective for $i = m + n$.

## Proof sketch

An $n$-connected CW pair is homotopy equivalent rel the subcomplex to a pair whose relative cells all have dimension $> n$, so we may assume the cells of $A - C$ have dimension $> m$ and those of $B - C$ dimension $> n$. A compact subset of a CW complex lies in a finite subcomplex, which reduces us to finitely many cells. By the compression criterion for relative homotopy groups, both claims reduce to deforming maps of cubes $I^k$, $k \le m+n$, into $(X, B, C)$ so that they land in $A$. Make such a map piecewise linear near chosen points of the cells, by the lemma used for cellular approximation; a dimension count on the preimages of these points then lets one push the map off the cells of $B - C$.

## Expansion

Two proof prerequisites remain to be linked:

- The piecewise linear approximation lemma for a single cell: if $Y$ is obtained from $W$ by attaching a cell $e^n$, every map $f\colon I^k \to Y$ is homotopic rel $f^{-1}(Y - e^n)$ to a map $f_1$ for which some simplex $\Delta^n \subset e^n$ has $f_1^{-1}(\Delta^n)$ a finite union of convex polyhedra, on each of which $f_1$ is the restriction of a linear surjection $\mathbb{R}^k \to \mathbb{R}^n$.
- Every compact subset of a CW complex meets only finitely many cells and lies in a finite subcomplex.

## Depends on

- [CW complexes](../cw-complex.md)
- [CW subcomplexes and CW pairs](../cw-subcomplex.md)
- [Connected space](../../../general-topology/connectedness/connected-space.md)
- [n-connected pair of spaces](n-connected-pair.md)
- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)
- [Maps induced on relative homotopy groups](relative-homotopy-induced-map.md)
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [CW replacement relative to a subcomplex](../mapping-cylinders/n-connected-cw-pair-high-cells-replacement.md)
- [Compression criterion for relative homotopy groups](homotopy-compression-criterion.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
