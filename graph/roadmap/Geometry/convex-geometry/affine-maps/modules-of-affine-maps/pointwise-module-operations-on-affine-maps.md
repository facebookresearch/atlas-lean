# Pointwise module operations on affine maps

Let $R$ be a partially ordered semiring with $0<1$ in which addition of a fixed scalar preserves and reflects order and multiplication on either side by a positive scalar preserves strict inequalities. Let $S$ be a semiring and $X$ an $R$-convex space. Let $M$ be an additive commutative monoid and a left module over both $R$ and $S$. Its actions commute: $s\cdot(r\cdot m)=r\cdot(s\cdot m)$ for all $s\in S$, $r\in R$ and $m\in M$. Give $M$ an $R$-convex structure in which combining points with nonnegative weights of finite support and sum one gives their $R$-weighted sum.

The set of maps $f:X\to M$ preserving finite $R$-convex combinations is a left $S$-module. Its zero is the constant zero map, and its addition and scalar action are given by $(f+g)(x)=f(x)+g(x)$ and $(s\cdot f)(x)=s\cdot f(x)$.

Source: Mathlib, [`Convexity.ConvexSpace.AffineMap.instModuleOfSMulCommClass`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/AffineMap/Module.lean#L74 "Convexity.ConvexSpace.AffineMap.instModuleOfSMulCommClass").
