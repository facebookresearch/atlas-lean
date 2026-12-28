# The cone of an affine simplex with a chosen apex

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities and $Y$ a convex space over $R$. For $n\ge 0$, let $s$ be an affine map from the standard $R$-simplex on $n$ vertices to $Y$, and let $y\in Y$. Its cone with apex $y$ is the affine map on the simplex with $n+1$ vertices whose value at vertex $0$ is $y$ and whose value at vertex $i+1$ is the old value of $s$ at vertex $i$, for $0\le i<n$.

## Sources

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.cone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/AffineMapCone.lean#L32 "Convexity.ConvexSpace.AffineMap.cone").
