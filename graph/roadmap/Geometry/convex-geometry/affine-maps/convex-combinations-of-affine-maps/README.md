# Convex combinations of affine maps

Let $R$ and $S$ be strictly ordered semirings, $X$ an $R$-convex space and $Y$ a space with commuting $R$- and $S$-convex combinations. The maps from $X$ to $Y$ that preserve $R$-convex combinations form an $S$-convex space: combine the maps by combining their values at each point of $X$.

## Idea

Fix an input. Evaluating a combination of maps at that input uses just the values there, with the original weights.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.isAffineMap_eval`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Defs.lean#L52 "Convexity.ConvexSpace.AffineMap.isAffineMap_eval").

## Statements

- [The pointwise convex structure on affine maps](the-pointwise-convex-structure-on-affine-maps.md)
- [A pointwise combination preserves affineness](a-pointwise-combination-preserves-affineness.md)
- [Evaluation at a point is affine on the space of maps](evaluation-at-a-point-is-affine-on-the-space-of-maps.md)

## In Mathlib

- [An affine map preserves an indexed convex combination](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean#L639 "Convexity.IsAffineMap.map_iConvexComb")
- [The image of a convex set under an affine map is convex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L111 "Convexity.IsConvexSet.image")
- [The inverse image of a convex set under an affine map is convex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L105 "Convexity.IsConvexSet.preimage")
