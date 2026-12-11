# Sine and cosine rules for triangles

For three points $A,B,C$ in an affine space with the metric induced by a real inner product on its translation space, write $XY$ for distance and $\theta$ for the unoriented angle at $B$. The cosine rule gives

$$
AC^2=AB^2+CB^2-2\,AB\cdot CB\cos\theta.
$$

Collinear and coincident points are allowed; if an arm of the angle has length zero, $\theta=\pi/2$.

## Idea

Stand at $B$ and look towards $A$ and $C$. The two distances from $B$ and the angle between those directions are the quantities that give the squared distance across from $B$.

Source: Mathlib, [the cosine rule at a vertex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Triangle.lean#L240 "EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle").

## Statements

- [The cosine rule for three points](cosine-rule.md)
- [The sine rule in product form](sine-rule.md)
