# Star-convex sets

Let $x$ be a point of a convex space over a strictly ordered semiring $R$. A set $S$ is star-convex at $x$ if for every $y\in S$ it contains all combinations of $x$ and $y$ with nonnegative weights summing to one. Membership of $x$ in $S$ is not a separate hypothesis.

## Idea

One endpoint stays fixed at the centre. Only the other endpoint ranges over the set when checking which segments it must contain.

Source: Mathlib, [`Convexity.IsStarConvexSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Star.lean#L49 "Convexity.IsStarConvexSet").

## Statements

- [Star-convexity at a specified point](star-convexity-at-a-point.md)
- [The centre belongs to a nonempty star-convex set](centre-of-a-nonempty-set.md)
- [Each point of a convex set is a star centre](star-convexity-of-a-convex-set.md)
- [A union of star-convex sets with a common centre](union-with-a-common-centre.md)

## Background

- [Segments in convex spaces](../segments-in-convex-spaces/README.md)
- [Convex sets in convex spaces](../convex-sets-in-convex-spaces/README.md)

## In Mathlib

- [The empty set is star-convex at every point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Star.lean#L52 "Convexity.IsStarConvexSet.empty")
