# The Pythagorean identity for a projected point

Let $P$ be an affine space modelled on a real or complex inner product space $V$, with its norm-induced metric. Let $S$ be a nonempty affine subspace with direction $U$. Assume every vector in $V$ splits as a sum of one in $U$ and one in $U^\perp$. Let $p\in P$, let $a\in S$, and let $q$ be the orthogonal projection of $p$ onto $S$. With $d$ the distance on $P$,

$$d(a,p)^2=d(a,q)^2+d(p,q)^2.$$

Source: Mathlib, [Projection, line 302](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Projection.lean#L302 "EuclideanGeometry.dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq").
