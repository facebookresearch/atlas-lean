# The axioms for finite convex combinations

Let $R$ be a semiring with a partial order such that $0<1$, translation preserves and reflects order, and multiplication on either side by a positive element preserves strict inequalities. For a set $X$, write $D_R(X)$ for the finitely supported functions $w:X\to R$ with $w(x)\ge 0$ and $\sum_x w(x)=1$. A convex structure on $X$ is a function $b:D_R(X)\to X$ satisfying two laws:

- If $\delta_x$ puts weight one at $x$, then $b(\delta_x)=x$.
- For every $a\in D_R(D_R(X))$, averaging the points $b(w)$ with weights $a(w)$ gives $b(v)$, where $v(x)=\sum_w a(w)w(x)$. In the first average, weights of equal points $b(w)$ are added together.

Source: Mathlib, [`Convexity.ConvexSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean#L382 "Convexity.ConvexSpace").
