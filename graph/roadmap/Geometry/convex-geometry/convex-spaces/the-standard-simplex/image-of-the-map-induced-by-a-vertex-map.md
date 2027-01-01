# The image of the map of standard simplices induced by a map of vertices

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities. For a set $X$ of vertices, let $\Delta_R(X)$ be the standard simplex on $X$: the set of functions $w\colon X\to R$ of finite support with $w(x)\ge 0$ for every $x\in X$ and $\sum_{x\in X}w(x)=1$. A map $f\colon X\to Y$ induces the map $f_*\colon\Delta_R(X)\to\Delta_R(Y)$ that adds up the weights over each fibre:

$$(f_*w)(y)=\sum_{x\in f^{-1}(y)}w(x).$$

A point $s\in\Delta_R(Y)$ lies in the image of $f_*$ if and only if $s(y)=0$ for every $y\in Y$ that is not in the image of $f$.

For example, let $R=\mathbb R$, let $n\ge 1$, and let $f\colon\{0,\dots,n-1\}\to\{0,\dots,n\}$ be the order-preserving injection that omits $i$. Then the image of $f_*\colon\Delta^{n-1}\to\Delta^n$ is the face of $\Delta^n$ on which the $i$-th coordinate is zero.

## Sources

Source: Mathlib, [`Convexity.StdSimplex.mem_range_map_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean#L227 "Convexity.StdSimplex.mem_range_map_iff").
