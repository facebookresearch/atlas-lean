# Parallelogram identity with a cosine correction

Work in a metric affine space modelled on a real inner product space, with distance induced by the norm of the displacement vector. Let $A,B,C,D$ be points such that the midpoint of $AC$ equals the midpoint of $BD$. For every point $X$ in the space,

$$
XA^2+XC^2=XB^2+XD^2+2\,BA\cdot DA\cdot\cos(\angle BAD).
$$

Here $XY$ denotes the distance between $X$ and $Y$. Angles are unoriented; if either arm has zero length, its angle is $\pi/2$.

Source: Mathlib, [`EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_add_two_mul_dist_mul_dist_mul_cos_angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L82 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_add_two_mul_dist_mul_dist_mul_cos_angle").
