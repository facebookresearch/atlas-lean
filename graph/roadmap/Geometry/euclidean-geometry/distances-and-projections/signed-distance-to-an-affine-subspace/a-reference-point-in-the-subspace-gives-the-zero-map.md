# A reference point in the subspace gives the zero map

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $S$ be a nonempty affine subspace with direction $U$. Assume each translation vector has a decomposition into a vector in $U$ and a vector in $U^\perp$. Write $\pi_S$ for orthogonal projection onto $S$. For $r\in P$, measure signed distance from $S$ along $r-\pi_S(r)$, with the zero direction assigned component zero. If $r\in S$, this signed-distance function on $P$ is the constant map with value zero.

Source: Mathlib, [SignedDist, line 267](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/SignedDist.lean#L267 "AffineSubspace.signedInfDist_eq_const_of_mem").
