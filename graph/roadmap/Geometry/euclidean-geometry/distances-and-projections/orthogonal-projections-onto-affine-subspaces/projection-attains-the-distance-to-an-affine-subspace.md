# Projection attains the distance to an affine subspace

Let $P$ be an affine space modelled on a real or complex inner product space $V$, with its norm-induced metric. Let $S$ be a nonempty affine subspace with direction $U$. Assume every vector in $V$ splits as a sum of one in $U$ and one in $U^\perp$. For $p\in P$, let $q$ be its orthogonal projection onto $S$. Writing $d$ for the distance on $P$, one has

$$d(p,q)=\inf_{a\in S}d(p,a).$$

Source: Mathlib, [Projection, line 334](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Projection.lean#L334 "EuclideanGeometry.dist_orthogonalProjection_eq_infDist").
