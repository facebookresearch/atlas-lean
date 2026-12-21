# Convex sets are the fixed points of the convex hull

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities and let $X$ be a convex space over $R$. For any subset $C\subseteq X$, its convex hull equals $C$ if and only if every finite convex combination of points of $C$ belongs to $C$. The weights are nonnegative elements of $R$ with sum one; $C$ need not be nonempty.

## Idea

Taking a hull adds just what is needed to get a convex superset. If $C$ is already convex it is itself one of the supersets used in the intersection; conversely, a set equal to its hull inherits convexity from the hull.

## Statements

- [The fixed-point criterion for convexity (`Convexity.convexHull_eq_self`)](the-fixed-point-criterion-for-convexity.md)

## In Mathlib

- [The convexity predicate tests weights of finite support carried by the set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L46 "Convexity.IsConvexSet")
