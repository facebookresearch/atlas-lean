# Distances and angles in Euclidean simplices

Let $p_0,\ldots,p_n$ be the affinely independent vertices of an $n$-simplex in a real inner product affine space with its norm distance. Suppose one real number is the distance between every two distinct vertices. Then, for every three distinct indices $i,j,k$, the unoriented angle at $p_j$ between $p_i$ and $p_k$ is $\pi/3$. If there are fewer than three vertices there is no triple to test.

## Idea

Pick three vertices and read the angle at the middle one. Equal edge lengths fix this angle in every such triangle, irrespective of the dimension of the surrounding simplex.

## Statements

- [Equal edge lengths give angles of sixty degrees](equal-edges.md)
- [Acute angles of a simplex](acute-angles.md)
- [Equilateral simplices are acute-angled](equilateral-implies-acute.md) — use this when only acuteness matters, not the exact angle.

## In Mathlib

- [Distances from a vertex and from its opposite face centroid to the simplex centroid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Simplex.lean#L70 "Affine.Simplex.dist_point_centroid")
