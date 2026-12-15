# An arbitrary intersection of convex sets is convex

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

Let $\mathcal{F}$ be any collection of subsets of $X$. If each member is closed under all finite convex combinations of its points (nonnegative weights summing to one), then the intersection of all members of $\mathcal{F}$ is convex in the same sense. The collection may be empty, in which case the intersection is $X$.

Source: Mathlib, [`Convexity.IsConvexSet.sInter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L82 "Convexity.IsConvexSet.sInter").
