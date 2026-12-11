# Evaluation at a point is affine on the space of maps

Let $R$ and $S$ be partially ordered semirings. In each, $0<1$, adding the same element preserves and reflects order, and multiplication on the left or right by a positive element preserves strict inequalities. Let $X$ be an $R$-convex space and let $Y$ carry both $R$- and $S$-convex structures. Assume the two structures on $Y$ commute: for an array of points with $R$-weights on one index and $S$-weights on the other, the two convex combinations may be taken in either order.

Let $A$ be the space of maps $X\to Y$ preserving finite $R$-convex combinations, with its pointwise $S$-convex structure. For each $x\in X$, the evaluation map $A\to Y$, $f\mapsto f(x)$, preserves every finite $S$-convex combination: evaluating the combined map gives the combination of the values with the same nonnegative weights summing to one.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.isAffineMap_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Defs.lean#L52 "Convexity.ConvexSpace.AffineMap.isAffineMap_eval").
