# Convex sets in convex spaces

In a convex space over a strictly ordered semiring $R$, a set is convex if it contains every finite convex combination supported on that set. The weights are nonnegative scalars with sum one.

## Idea

Look at the points that carry weight. When they all lie in the set, their weighted average must stay there too; points with weight zero need not lie in the set.

Source: Mathlib, [`Convexity.IsConvexSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L46 "Convexity.IsConvexSet").

## Statements

- [Convexity by finite combinations](closure-under-finite-convex-combinations.md)
- [An arbitrary intersection of convex sets is convex](intersection-of-convex-sets.md)
- [Two-point combinations suffice over a linearly ordered field](binary-convexity-test.md)

## Background

- [Segments in convex spaces](../segments-in-convex-spaces/README.md)
