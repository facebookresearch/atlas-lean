# Interior and boundary of a manifold

Let $M$ be a topological space charted on a topological space $H$, with a model with corners $I:H\to E$ in a normed vector space $E$ over a nontrivially normed field $k$. To test a point $x\in M$, take its chosen chart $e_x$ and look at $I(e_x(x))$. The **interior** of $M$ consists of the points for which this coordinate lies in the interior of $I(H)$ in $E$. The **boundary** of $M$ consists of the points for which it lies in the frontier of $I(H)$ in $E$.

## Idea

These are properties of a point of the charted space, not of an embedding of $M$ into some larger space. The definitions use the chosen chart at the point. On a manifold of class at least $C^1$, any atlas chart containing the point gives the same boundary test.

## Statements

- [Interior of a manifold](interior-of-a-manifold.md)
- [Boundary of a manifold](boundary-of-a-manifold.md)
- [Every point is interior or boundary](every-point-is-interior-or-boundary.md)
- [Recognising a boundary point in any atlas chart](recognising-a-boundary-point-in-any-atlas-chart.md)
- [The interior of a C^1 manifold is open](interior-of-a-c1-manifold-is-open.md)
- [Manifold without boundary](manifold-without-boundary.md)

## Background

- [Extended charts](../extended-charts/README.md)

## In Mathlib

- [Interior point in the chosen chart](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean#L93 "ModelWithCorners.IsInteriorPoint")
- [Boundary point in the chosen chart](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean#L98 "ModelWithCorners.IsBoundaryPoint")

## Sources

Source: Mathlib, [`ModelWithCorners.interior`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean#L102 "ModelWithCorners.interior").
