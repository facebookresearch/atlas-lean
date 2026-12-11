# The open segment between two points

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

For any $x,y\in X$, the **open segment** from $x$ to $y$ consists of their two-point convex combinations in which both weights are strictly positive: $a>0$ on $x$, $b>0$ on $y$, and $a+b=1$. The positivity condition is on the weights; the definition does not require $x\ne y$.

Source: Mathlib, [`Convexity.Ioo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Segment.lean#L44 "Convexity.Ioo").
