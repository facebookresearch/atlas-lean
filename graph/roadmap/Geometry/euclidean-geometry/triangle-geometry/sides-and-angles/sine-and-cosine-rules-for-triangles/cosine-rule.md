# The cosine rule for three points

Let $A,B,C$ be points in an affine space with the metric induced by a real inner product on its translation space. Write $XY$ for the distance between $X$ and $Y$. The square of the side opposite the unoriented angle at $B$ is

$$
AC^2=AB^2+CB^2-2\,AB\cdot CB\cos(\angle ABC).
$$

No noncollinearity or distinctness is required. An angle with a zero-length arm is $\pi/2$.

Source: Mathlib, [`EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Triangle.lean#L240 "EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle").
