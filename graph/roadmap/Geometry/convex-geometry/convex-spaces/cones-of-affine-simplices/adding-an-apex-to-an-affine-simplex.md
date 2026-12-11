# Adding an apex to an affine simplex

Let $R$ be a semiring with a partial order such that $0<1$, translation preserves and reflects order, and multiplication on either side by a positive element preserves strict inequalities. Let $Y$ be an $R$-convex space and $n\ge 0$ an integer. Suppose $s$ is an affine map to $Y$ from the standard simplex on the vertices $0,\ldots,n-1$, and $y\in Y$. The cone of $s$ with apex $y$ is the affine extension from $n+1$ vertices with value $y$ at vertex $0$ and $s(\delta_j)$ at vertex $j+1$ for $0\le j<n$, where $\delta_j$ puts all the weight at $j$. For $n=0$ there are no old vertex values.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.cone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMapCone.lean#L32 "Convexity.ConvexSpace.AffineMap.cone").
