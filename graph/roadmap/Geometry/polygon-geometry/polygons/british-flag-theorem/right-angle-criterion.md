# Right angles characterised by opposite-corner distances

Work in a metric affine space modelled on a real inner product space, with distance induced by the norm of the displacement vector. Let $A,B,C,D$ be points such that the midpoint of $AC$ equals the midpoint of $BD$. For each point $X$ of the space,

$$
XA^2+XC^2=XB^2+XD^2\quad\Longleftrightarrow\quad \angle BAD=\pi/2.
$$

Here $XY$ denotes the distance between $X$ and $Y$. Angles are unoriented; if either arm has zero length, its angle is $\pi/2$.

Source: Mathlib, [`EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L92 "EuclideanGeometry.dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two").
