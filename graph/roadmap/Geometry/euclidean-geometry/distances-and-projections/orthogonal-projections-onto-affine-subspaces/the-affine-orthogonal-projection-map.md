# The affine orthogonal projection map

Let $P$ be an affine space modelled on a real or complex inner product space $V$, with its norm-induced metric. Let $S$ be a nonempty affine subspace with direction $U$. Assume every vector in $V$ splits as a sum of one in $U$ and one in $U^\perp$. Choose $a\in S$ and write $\pi_U$ for the linear projection which keeps the $U$ component. Orthogonal projection onto $S$ is the continuous affine map $\pi_S:P\to S$ given by

$$\pi_S(x)=a+\pi_U(x-a).$$

Source: Mathlib, [Projection, line 42](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Projection.lean#L42 "EuclideanGeometry.orthogonalProjection").
