# A pointwise combination preserves affineness

Let $R$ and $S$ be partially ordered semirings. In each, $0<1$, adding the same element preserves and reflects order, and multiplication on the left or right by a positive element preserves strict inequalities. Let $X$ be an $R$-convex space and let $Y$ carry both $R$- and $S$-convex structures. Assume the two structures on $Y$ commute: for an array of points with $R$-weights on one index and $S$-weights on the other, the two convex combinations may be taken in either order.

For any index set $I$, let $f_i:X\to Y$ preserve finite $R$-convex combinations for every $i\in I$. Choose weights $w_i\in S$ with $w_i\ge 0$, only finitely many nonzero, and $\sum_i w_i=1$. Define $h(x)$ to be the $S$-convex combination of the points $f_i(x)$ with these weights. Then $h$ preserves finite $R$-convex combinations.

Source: Mathlib, [`Convexity.IsAffineMap.iConvexComb`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Defs.lean#L32 "Convexity.IsAffineMap.iConvexComb").
