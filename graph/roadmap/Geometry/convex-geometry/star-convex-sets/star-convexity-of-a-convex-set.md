# Each point of a convex set is a star centre

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

Suppose $S\subseteq X$ contains every finite convex combination of its points with nonnegative weights summing to one. For any $x\in S$, the set $S$ is star-convex at $x$: it contains every two-point convex combination of $x$ and $y$ with such weights whenever $y\in S$.

Source: Mathlib, [`Convexity.IsConvexSet.isStarConvexSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Star.lean#L92 "Convexity.IsConvexSet.isStarConvexSet").
