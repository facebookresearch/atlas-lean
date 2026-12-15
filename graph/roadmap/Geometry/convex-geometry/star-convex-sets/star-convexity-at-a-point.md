# Star-convexity at a specified point

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

Fix $x\in X$ and a subset $S\subseteq X$. The set $S$ is **star-convex at $x$** if, for every $y\in S$ and every pair of weights $a,b\ge 0$ with $a+b=1$, the convex combination with weight $a$ on $x$ and $b$ on $y$ belongs to $S$. This condition quantifies over $y\in S$ without requiring $S$ to be nonempty or assuming $x\in S$.

Source: Mathlib, [`Convexity.IsStarConvexSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Star.lean#L49 "Convexity.IsStarConvexSet").
