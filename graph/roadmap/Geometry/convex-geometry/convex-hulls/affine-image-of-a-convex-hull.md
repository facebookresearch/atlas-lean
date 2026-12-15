# Taking a convex hull commutes with affine images

Let $X$ and $Y$ be convex spaces over the same partially ordered semiring $R$, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

Let $f:X\to Y$ be affine, meaning that it preserves finite convex combinations with nonnegative weights summing to one. For every $S\subseteq X$, the image of the convex hull of $S$ is the convex hull of its image:

$$
f(\operatorname{conv}_R(S))=\operatorname{conv}_R(f(S)).
$$

Here $\operatorname{conv}_R$ takes the smallest convex superset in the respective space.

Source: Mathlib, [`Convexity.IsAffineMap.image_convexHull`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Hull.lean#L115 "Convexity.IsAffineMap.image_convexHull").
