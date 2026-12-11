# Adjoining the second endpoint gives the closed segment

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

For $x,y\in X$, take the half-open segment from $x$ to $y$ (weight on $x$ strictly positive, weight on $y$ nonnegative, weights summing to one). Its union with $\{y\}$ is exactly the closed segment from $x$ to $y$, where either weight may be zero.

Source: Mathlib, [`Convexity.Ico_insert`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Segment.lean#L177 "Convexity.Ico_insert").
