# Derivative of a pointwise reciprocal

Let $K$ and $L$ be nontrivially normed fields with $L$ a normed algebra over $K$. Let $u:K\to L$ have derivative $u'$ at $x\in K$ and suppose $u(x)\ne0$. The function $t\mapsto u(t)^{-1}$ has derivative $-u'/u(x)^2$ at $x$. The reciprocal function is taken to be zero wherever $u$ vanishes; the derivative assertion excludes these points.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`HasDerivAt.inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L102-L115 "HasDerivAt.inv") and [`DivisionRing.inv_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Defs.lean#L116-L121).
