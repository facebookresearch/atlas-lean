# Pairing specified derivatives along a subset

Let $M,N,P$ be charted topological spaces with models with corners in normed spaces over one nontrivially normed field $k$. Fix $S\subseteq M$, $x\in M$ and maps $f:M\to N$, $g:M\to P$. Suppose continuous $k$-linear maps $A:T_xM\to T_{f(x)}N$ and $B:T_xM\to T_{g(x)}P$ are manifold derivatives of $f,g$ at $x$ within $S$, respectively. For the product model on $N\times P$, the map $y\mapsto(f(y),g(y))$ has $v\mapsto(A(v),B(v))$ as a derivative at $x$ within $S$. This asserts that the specified map is a derivative, not that it is the only one.

Source: Mathlib, [`HasMFDerivWithinAt.prodMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean#L215 "HasMFDerivWithinAt.prodMk").
