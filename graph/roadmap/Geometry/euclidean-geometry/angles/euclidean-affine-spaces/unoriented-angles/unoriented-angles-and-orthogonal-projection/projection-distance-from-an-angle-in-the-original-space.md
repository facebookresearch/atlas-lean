# Projection distance from an angle in the original space

Let $P$ be an affine space modelled on a real inner product space, with distance given by the norm of the displacement vector. Let $S$ be an affine subspace of $P$ and $Q\in S$. Assume every vector of the model space is the sum of a vector in the direction space of $S$ and a vector perpendicular to that space. For $X\in P$, write $H$ for its orthogonal projection onto $S$. Writing $d$ for distance, one has

$$
d(X,H)=\sin(\angle XQH)\,d(X,Q).
$$

The angle is taken at $Q$; it has value $\pi/2$ if $X=Q$ or $H=Q$.

Source: [Mathlib, `EuclideanGeometry.dist_orthogonalProjection_eq_sin_mul_dist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Projection.lean#L45 "EuclideanGeometry.dist_orthogonalProjection_eq_sin_mul_dist").
