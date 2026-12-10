# Parallelogram identity with an inner-product correction

Work in a metric affine space modelled on a real inner product space, with distance induced by the norm of the displacement vector. Let $A,B,C,D$ be points such that the midpoint of $AC$ equals the midpoint of $BD$. For every point $X$ in the space,

$$
XA^2+XC^2=XB^2+XD^2+2\langle B-A,D-A\rangle.
$$

Here $XY$ denotes the distance between $X$ and $Y$. The inner product is taken between the two displacement vectors based at $A$.

Source: Mathlib, [`EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_add_two_mul_inner`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L69 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_add_two_mul_inner").
