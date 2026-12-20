# The standard simplex on a set of vertices

Let $I$ be any set of vertices and let $R$ be a commutative additive monoid with a distinguished element $1$ and a relation $\le$. The standard simplex on $I$ with coefficients in $R$ consists of finitely supported weights $w:I\to R$ such that $0\le w(i)$ for every $i$ and the sum of the weights over their support is $1$. No finiteness of $I$ or multiplication in $R$ is required.

## Idea

Even with infinitely many vertices, a single point uses only finitely many weights. With real coefficients, equal weights on a nonempty finite subset give its barycentre.

## Statements

- [Finitely supported nonnegative weights with unit sum (`Convexity.StdSimplex`)](finitely-supported-nonnegative-weights-with-unit.md)

## In Mathlib

- [Over a linearly ordered field, the barycentre gives equal weights to a nonempty finite set of vertices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Barycenter.lean#L23 "Convexity.StdSimplex.subBarycenter")
- [Coning an affine simplex to a point inserts a new first vertex and retains the old vertex values](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMapCone.lean#L32 "Convexity.ConvexSpace.AffineMap.cone")
