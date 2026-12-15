# Convexity by finite combinations

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

A subset $S\subseteq X$ is **convex** if the following holds for every assignment of nonnegative weights in $R$ to points of $X$: if only finitely many weights are nonzero, their sum is one, and every point with nonzero weight belongs to $S$, then the convex combination specified by those weights belongs to $S$. No nonemptiness assumption is made on $S$.

Source: Mathlib, [`Convexity.IsConvexSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Set.lean#L46 "Convexity.IsConvexSet").
