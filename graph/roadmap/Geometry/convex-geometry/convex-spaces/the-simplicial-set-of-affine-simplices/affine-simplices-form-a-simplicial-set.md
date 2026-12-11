# Affine simplices form a simplicial set

Let $R$ be a semiring with a partial order such that $0<1$, translation preserves and reflects order, and multiplication on either side by a positive element preserves strict inequalities. For an $R$-convex space $Y$, write $\Delta_R^n$ for the nonnegative weights of total one on $\{0,\ldots,n\}$. The simplicial set assigned to $Y$ has as its $n$-simplices all affine maps $s:\Delta_R^n\to Y$, for each integer $n\ge0$. For an order-preserving map $u:\{0,\ldots,m\}\to\{0,\ldots,n\}$ the structure map takes $s$ to $s\circ u_*$, where $u_*:\Delta_R^m\to\Delta_R^n$ adds the weights over each fibre of $u$.

Source: Mathlib, [`Convexity.ConvexSpace.toSSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/ToSSet.lean#L50 "Convexity.ConvexSpace.toSSet").
