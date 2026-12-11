# The half-open segment from a first point to a second

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

For any $x,y\in X$, the **half-open segment** from $x$ to $y$ consists of the two-point convex combinations with weight $a>0$ on $x$ and weight $b\ge 0$ on $y$, subject to $a+b=1$. This includes the case $x=y$.

Source: Mathlib, [`Convexity.Ico`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Segment.lean#L51 "Convexity.Ico").
