# Oriented angles in the Euclidean plane

Let $A$, $B$ and $C$ be arbitrary points of a Euclidean affine plane with an oriented two-dimensional real inner product space of translations. The angle at $B$ from $A$ to $C$ is the turn from the displacement $A-B$ to the displacement $C-B$, modulo $2\pi$. It is zero if $A=B$ or $C=B$.

## Idea

Read the three points from the middle one: stand at $B$, face $A$, and turn to face $C$. The order of the two sightlines is part of the definition.

Source: Mathlib, [`EuclideanGeometry.oangle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Affine.lean#L43 "EuclideanGeometry.oangle").

## Statements

- [The oriented angle at a vertex](angle-at-a-point.md)
- [Collinearity detected by an oriented angle](collinearity.md)
- [Continuity of the angle at a moving vertex](continuity.md)
