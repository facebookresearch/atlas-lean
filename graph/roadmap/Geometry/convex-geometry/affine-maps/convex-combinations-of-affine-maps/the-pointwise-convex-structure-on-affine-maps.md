# The pointwise convex structure on affine maps

Let $R$ and $S$ be partially ordered semirings. In each, $0<1$, adding the same element preserves and reflects order, and multiplication on the left or right by a positive element preserves strict inequalities. Let $X$ be an $R$-convex space and let $Y$ carry both $R$- and $S$-convex structures. Assume the two structures on $Y$ commute: for an array of points with $R$-weights on one index and $S$-weights on the other, the two convex combinations may be taken in either order.

Let $A$ consist of the functions from $X$ to $Y$ that preserve finite $R$-convex combinations. There is an $S$-convex structure on $A$ with the following operation. Given nonnegative weights $w(f)\in S$ on $A$, of finite support and sum one, their combination is the map whose value at each $x\in X$ is the combination in $Y$ of the points $f(x)$ with weights $w(f)$. This operation returns $f$ for unit weight on $f$ and agrees with flattening a combination of combinations.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.instConvexSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Defs.lean#L41 "Convexity.ConvexSpace.AffineMap.instConvexSpace").
