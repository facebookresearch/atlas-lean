# British flag theorem

Work in a metric affine space modelled on a real inner product space, with distance induced by the norm of the displacement vector. Let $A,B,C,D$ be points such that the midpoint of $AC$ equals the midpoint of $BD$. If $\angle BAD=\pi/2$, then for every point $X$ the sum of its squared distances to $A$ and $C$ equals that to $B$ and $D$. Angles are unoriented; if either arm has zero length, its angle is $\pi/2$.

## Idea

The common midpoint identifies the two opposite pairs. The parallelogram identity below measures the difference between their squared-distance sums by an inner product of the two sides at $A$, independent of the point $X$.

## Statements

- [British flag theorem for opposite corners](opposite-corners.md)
- [Right angles characterised by opposite-corner distances](right-angle-criterion.md)
- [Parallelogram identity with an inner-product correction](inner-product-correction.md)
- [Parallelogram identity with a cosine correction](cosine-correction.md)

## In Mathlib

- [Vector form of the identity with its inner-product correction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L46 "InnerProductGeometry.norm_sq_add_norm_sub_add_sq_eq_norm_sub_sq_add_norm_sub_sq_add_two_mul_inner").
- [Vector form of the orthogonality criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/BritishFlag.lean#L53 "InnerProductGeometry.norm_sq_add_norm_sub_add_sq_eq_norm_sub_sq_add_norm_sub_sq_iff_inner_eq_zero").
