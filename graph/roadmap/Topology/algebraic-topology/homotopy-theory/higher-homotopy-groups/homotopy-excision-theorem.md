# Homotopy excision theorem: for a CW complex X = A ∪ B of subcomplexes with A ∩ B = C nonempty and connected, if (A, C) is m-connected and (B, C) is n-connected, then π_i(A, C) → π_i(X, B) is an isomorphism for i < m + n and a surjection for i = m + n

Let $X$ be a CW complex that is the union of two subcomplexes $A$ and $B$ whose intersection $C = A \cap B$ is nonempty and connected, and fix a basepoint $x_0 \in C$. Let $m, n \ge 0$ be integers such that the pair $(A, C)$ is $m$-connected and the pair $(B, C)$ is $n$-connected. Then for $i \ge 1$ the map of relative homotopy groups $\pi_i(A, C, x_0) \to \pi_i(X, B, x_0)$ induced by the inclusion $(A, C) \hookrightarrow (X, B)$ is a bijection for $i < m + n$ (an isomorphism of groups when $i \ge 2$) and is surjective for $i = m + n$.

## Proof sketch

An $n$-connected CW pair is homotopy equivalent rel the subcomplex to a pair whose relative cells all have dimension $> n$, so we may assume the cells of $A - C$ have dimension $> m$ and those of $B - C$ dimension $> n$. A compact subset of a CW complex lies in a finite subcomplex, which reduces us to finitely many cells. By the compression criterion for relative homotopy groups, both claims reduce to deforming maps of cubes $I^k$, $k \le m+n$, into $(X, B, C)$ so that they land in $A$. Make such a map piecewise linear near chosen points of the cells, by the lemma used for cellular approximation; a dimension count on the preimages of these points then lets one push the map off the cells of $B - C$.

## Depends on

- [CW complexes](../cw-complex.md)
- [n-connected pair of spaces](n-connected-pair.md)
- [Relative homotopy groups of a pair of spaces](relative-homotopy-group.md)

## Proof depends on

- [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cw-subcomplex.md)
- [Map $f_*\colon \pi_n(X, A, x_0) \to \pi_n(Y, B, f(x_0))$ induced on relative homotopy groups by a map of pairs $f\colon (X, A) \to (Y, B)$, $[g] \mapsto [f \circ g]$, a homomorphism for $n \ge 2$](relative-homotopy-induced-map.md)
- [Compression criterion: a map (D^n, S^{n−1}, s_0) → (X, A, x_0) represents zero in π_n(X, A, x_0) iff it is homotopic rel S^{n−1} to a map into A](homotopy-compression-criterion.md)
- [Compact subset](../../../compactness/compact-subsets/compact-subset.md)
- [Piecewise-linear approximation lemma on an attached cell](homotopy-excision/pl-cell-approximation-lemma.md)

## Expansion

- Prove that an $n$-connected [CW pair](../cw-subcomplex.md) $(X, A)$ is homotopy equivalent relative to $A$ to a CW pair $(Z, A)$ whose cells in $Z \setminus A$ all have dimension greater than $n$ (Hatcher, *Algebraic Topology*, Section 4.1, Proposition 4.15, pp. 353–354).
- Prove that every [compact subset](../../../compactness/compact-subsets/compact-subset.md) of a [CW complex](../cw-complex.md) is contained in a finite subcomplex (Hatcher, *Algebraic Topology*, Appendix, Proposition A.1, p. 520).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
