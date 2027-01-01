# Pointwise convex combinations of affine maps

Let $R$ and $S$ each be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities. Let $X$ be an $R$-convex space and let $Y$ carry $R$- and $S$-convex combinations that commute: taking the two weighted combinations of a rectangular array in either order gives the same point. Suppose each $f_i:X\to Y$ preserves finite $R$-convex combinations. For any nonnegative finitely supported $S$-weights $w_i$ with sum one, the function sending $x$ to the $S$-convex combination of the values $f_i(x)$ with weights $w_i$ also preserves finite $R$-convex combinations.

## Idea

Testing the resulting map on a combination of input points produces two families of weights: one for the maps and one for the input points. Commutation on the target is precisely what allows the order of averaging to be exchanged.

The maps from $X$ to $Y$ that preserve finite $R$-convex combinations therefore form an $S$-convex space. Fix an input. Evaluating a combination of maps at that input uses just the values there, with the original weights.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.isAffineMap_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Defs.lean#L52 "Convexity.ConvexSpace.AffineMap.isAffineMap_eval").

When the values lie in a module on which the two kinds of scalars commute, and the convex combinations there are weighted sums, the maps also have [pointwise module operations](../modules-of-affine-maps/pointwise-module-operations-on-affine-maps.md), and the pointwise convex structure is the weighted-sum structure.

## Statements

- [Pointwise averaging preserves affine maps (`Convexity.IsAffineMap.iConvexComb`)](pointwise-averaging-preserves-affine-maps.md)
- [The pointwise convex structure on affine maps (`Convexity.ConvexSpace.AffineMap.instConvexSpace`)](the-pointwise-convex-structure-on-affine-maps.md)
- [Evaluation at a point is affine on the space of maps (`Convexity.ConvexSpace.AffineMap.isAffineMap_eval`)](evaluation-at-a-point-is-affine-on-the-space-of-maps.md)

## In Mathlib

- [An affine map preserves an indexed convex combination](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean#L639 "Convexity.IsAffineMap.map_iConvexComb")
- [The image of a convex set under an affine map is convex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L111 "Convexity.IsConvexSet.image")
- [The inverse image of a convex set under an affine map is convex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L105 "Convexity.IsConvexSet.preimage")
