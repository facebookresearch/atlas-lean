# Convex hulls

In a convex space over a strictly ordered semiring $R$, the convex hull sends each subset to the smallest convex set containing it. Convexity here means closure under finite convex combinations with nonnegative weights summing to one.

## Idea

Think of a convex superset as a test for membership in the hull: the points that pass every test are exactly the points of the hull.

Source: Mathlib, [`Convexity.mem_convexHull_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Hull.lean#L45 "Convexity.mem_convexHull_iff").

A set equals its convex hull exactly when it is convex: this is [the fixed-point criterion for convexity](../convex-sets-are-the-fixed-points-of-the-convex-h/the-fixed-point-criterion-for-convexity.md).

## Statements

- [The convex hull of a subset](convex-hull-operator.md)
- [Taking a convex hull commutes with affine images](affine-image-of-a-convex-hull.md)

## Background

- [Convex sets in convex spaces](../convex-sets-in-convex-spaces/README.md)
