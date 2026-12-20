# The unit-weight and iterated-average laws

Let $R$ be a partially ordered semiring in which $0<1$, adding a fixed scalar preserves and reflects order, and multiplying on either side by a positive scalar preserves strict inequalities. For a set $X$, let $D(X)$ consist of finitely supported nonnegative $R$-valued weights on $X$ of total one. A convex structure on $X$ is an operation $b:D(X)\to X$. It must send the unit weight at each $x$ to $x$. For weights $A\in D(D(X))$, averaging the points $b(w)$ with weights $A(w)$ must give $b(v)$, where $v(x)=\sum_w A(w)w(x)$. In the first average, the weights of coincident points are added.

## Sources

Source: Mathlib, [`Convexity.ConvexSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean#L382 "Convexity.ConvexSpace").
