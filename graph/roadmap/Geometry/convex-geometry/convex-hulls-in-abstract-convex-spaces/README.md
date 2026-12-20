# Convex hulls in abstract convex spaces

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities and let $X$ be a convex space over $R$. The convex hull of $S\subseteq X$ is the smallest subset containing $S$ that contains every finite convex combination of its own points. Such combinations use nonnegative weights summing to one. Equivalently, the hull is the intersection of all convex supersets of $S$.

## Idea

To exclude a point from the hull it suffices to find one convex set that contains $S$ but misses that point. No ambient vector space or topology is needed for this test.

## Statements

- [The least convex set containing a subset (`Convexity.convexHull`)](the-least-convex-set-containing-a-subset.md)

## In Mathlib

- [Convexity requires closure under each finitely supported convex combination carried by the set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L46 "Convexity.IsConvexSet")
