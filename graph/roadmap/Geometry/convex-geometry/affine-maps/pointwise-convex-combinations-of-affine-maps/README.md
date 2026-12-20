# Pointwise convex combinations of affine maps

Let $R$ and $S$ each be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities. Let $X$ be an $R$-convex space and let $Y$ carry $R$- and $S$-convex combinations that commute: taking the two weighted combinations of a rectangular array in either order gives the same point. Suppose each $f_i:X\to Y$ preserves finite $R$-convex combinations. For any nonnegative finitely supported $S$-weights $w_i$ with sum one, the function sending $x$ to the $S$-convex combination of the values $f_i(x)$ with weights $w_i$ also preserves finite $R$-convex combinations.

## Idea

Testing the resulting map on a combination of input points produces two families of weights: one for the maps and one for the input points. Commutation on the target is precisely what allows the order of averaging to be exchanged.

## Statements

- [Pointwise averaging preserves affine maps (`Convexity.IsAffineMap.iConvexComb`)](pointwise-averaging-preserves-affine-maps.md)

## In Mathlib

- [For compatible module-valued maps with commuting scalar actions, the pointwise convex structure is the weighted-sum structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Module.lean#L106 "Convexity.ConvexSpace.AffineMap.instIsModuleConvexSpace")
