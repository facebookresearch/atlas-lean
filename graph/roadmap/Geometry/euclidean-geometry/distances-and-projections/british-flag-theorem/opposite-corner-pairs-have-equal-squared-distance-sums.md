# Opposite corner pairs have equal squared-distance sums

Let $P$ be an affine space modelled on a real inner product space, with distance $d$ induced by the norm of displacement vectors. Let $A,B,C,D$ be points of $P$ such that the midpoints of $AC$ and $BD$ coincide. The angle $\angle BAD$ is the unoriented angle between $B-A$ and $D-A$, taken to be $\pi/2$ when either vector is zero. Suppose $\angle BAD=\pi/2$. For every point $X\in P$, whether or not it lies in the affine span of the corners,

$$d(X,A)^2+d(X,C)^2=d(X,B)^2+d(X,D)^2.$$

Source: Mathlib, [BritishFlag, line 102](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L102 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_of_angle_eq_pi_div_two").
