# The convex hull of a subset

Let $X$ be a convex space over $R$. The scalar semiring $R$ is partially ordered, with $0<1$. Adding a fixed scalar preserves and reflects the order, and multiplication on either side by a positive scalar preserves strict inequalities.

The **convex hull** is the closure operator on subsets of $X$ that sends $S$ to the intersection of all convex supersets of $S$, that is, the smallest set containing $S$ that is closed under finite convex combinations. These combinations use nonnegative weights with sum one. Each set is contained in its hull; taking hulls preserves inclusion, and taking the hull twice gives the same set as taking it once.

Source: Mathlib, [`Convexity.convexHull`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Hull.lean#L28 "Convexity.convexHull").
