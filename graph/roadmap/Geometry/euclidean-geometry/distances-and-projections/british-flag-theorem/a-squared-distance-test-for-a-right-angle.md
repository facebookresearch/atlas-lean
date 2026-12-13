# A squared-distance test for a right angle

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $A,B,C,D$ be points of $P$ such that the midpoints of $AC$ and $BD$ coincide. The angle $\angle BAD$ is the unoriented angle between $B-A$ and $D-A$, taken to be $\pi/2$ when either vector is zero. For each $X\in P$, the equality

$$d(X,A)^2+d(X,C)^2=d(X,B)^2+d(X,D)^2$$

holds if and only if $\angle BAD=\pi/2$.

Source: Mathlib, [BritishFlag, line 92](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L92 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two").
