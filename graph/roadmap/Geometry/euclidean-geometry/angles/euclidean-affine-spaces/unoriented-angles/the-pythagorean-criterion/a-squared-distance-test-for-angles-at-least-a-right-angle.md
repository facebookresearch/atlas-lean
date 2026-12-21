# A squared-distance test for angles at least a right angle

Let $P$ be an affine space modelled on a real inner product space, with distance given by the norm of the displacement vector. For points $A,B,C\in P$, write $\angle ABC$ for the unoriented angle at $B$; it is $\pi/2$ when either endpoint equals $B$. Writing $d$ for distance, one has

$$
d(A,B)^2+d(C,B)^2\leq d(A,C)^2\quad\Longleftrightarrow\quad\pi/2\leq\angle ABC.
$$

Source: [Mathlib, `EuclideanGeometry.dist_sq_add_dist_sq_le_dist_sq_iff_pi_div_two_le_angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/RightAngle.lean#L335 "EuclideanGeometry.dist_sq_add_dist_sq_le_dist_sq_iff_pi_div_two_le_angle").
