# Triangle inequality for angles

For three vectors in a real inner product space, the angle from the first to the last is at most the sum of the two angles through the middle vector. All three angles are unoriented, with value $\pi/2$ for a pair containing zero.

## Idea

Compare a single change of direction with two changes through an intermediate direction. It is the sum of the latter two angles that bounds the first.

Source: [Mathlib, `InnerProductGeometry.angle_le_angle_add_angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/TriangleInequality.lean#L191 "InnerProductGeometry.angle_le_angle_add_angle").

## Statements

- [Bounding the angle between two vectors via a third](bounding-the-angle-between-two-vectors-via-a-third.md)
- [Equality in the angular triangle inequality](equality-in-the-angular-triangle-inequality.md)
- [Three angles at a common vertex](three-angles-at-a-common-vertex.md) — The same bound for angles based at a point.

## Background

- [Angles between vectors](../angles-between-vectors/README.md)
- [Angles at a point](../angles-at-a-point/README.md)
