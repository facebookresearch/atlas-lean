# The correction term for a parallelogram

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $A,B,C,D$ be points of $P$ such that the midpoints of $AC$ and $BD$ coincide. For any $X\in P$ the difference of the diagonal sums is

$$\bigl(d(X,A)^2+d(X,C)^2\bigr)-\bigl(d(X,B)^2+d(X,D)^2\bigr)=2\langle B-A,D-A\rangle.$$

Source: Mathlib, [BritishFlag, line 69](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L69 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_add_two_mul_inner").
