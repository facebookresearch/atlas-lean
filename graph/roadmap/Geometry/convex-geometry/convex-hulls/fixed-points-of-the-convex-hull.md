# The fixed points of the convex hull

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

For every subset $C\subseteq X$, its convex hull (the smallest convex set containing $C$) equals $C$ if and only if $C$ is closed under all finite convex combinations of its points (nonnegative weights summing to one). There is no nonemptiness condition on $C$.

Source: Mathlib, [`Convexity.convexHull_eq_self`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Hull.lean#L58 "Convexity.convexHull_eq_self").
