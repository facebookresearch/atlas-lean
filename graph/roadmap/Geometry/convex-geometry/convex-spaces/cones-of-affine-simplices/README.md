# Cones of affine simplices

Let an affine map take the simplex on $n$ vertices into a convex space over a strictly ordered semiring. Coning it to a point of that space gives an affine map on $n+1$ vertices: insert the chosen point first and keep the old vertex values in order.

## Idea

Read the cone by its vertex values. The apex is a new first value, rather than a replacement for one of the old ones.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.cone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMapCone.lean#L32 "Convexity.ConvexSpace.AffineMap.cone").

## Statements

- [Adding an apex to an affine simplex](adding-an-apex-to-an-affine-simplex.md)
- [Coning commutes with affine postcomposition](coning-commutes-with-affine-postcomposition.md)

## Background

- [Affine maps between convex spaces](../affine-maps-between-convex-spaces/README.md)
