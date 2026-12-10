# The diagonal product in Ptolemy’s theorem

Work in a metric affine space modelled on a real inner product space, with distance induced by the norm of the displacement vector. Let $A,B,C,D$ lie at a common distance from some centre. Suppose there is a point $X$ with the two unoriented angles $\angle AXC=\pi$ and $\angle BXD=\pi$. Then

$$
AB\cdot CD+BC\cdot DA=AC\cdot BD.
$$

Here $XY$ denotes the distance between $X$ and $Y$. Angles are unoriented; if either arm has zero length, its angle is $\pi/2$.

Source: Mathlib, [`EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Ptolemy.lean#L57 "EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical").
