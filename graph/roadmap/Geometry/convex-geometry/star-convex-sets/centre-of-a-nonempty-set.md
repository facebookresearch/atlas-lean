# The centre belongs to a nonempty star-convex set

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

Suppose $S\subseteq X$ is nonempty and star-convex at $x\in X$: for every $y\in S$, the entire closed segment from $x$ to $y$ lies in $S$. Then $x\in S$. Here the segment consists of the two-point convex combinations with nonnegative weights summing to one.

Source: Mathlib, [`Convexity.IsStarConvexSet.mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Star.lean#L95 "Convexity.IsStarConvexSet.mem").
