# One semilinear argument followed by a multilinear map

Let $n$ be a natural number and let $\sigma:R\to S$ be a homomorphism from a semiring to a commutative semiring. Let $f$ be a map from a tuple of $n+1$ input $R$-modules to an $S$-module, additive in each argument and taking scaling by $r\in R$ in any one argument to scaling by $\sigma(r)$ in the output. Left currying sends a first input $x$ to the map on the remaining $n$ inputs given by $u\mapsto f(x,u)$, where $(x,u)$ prepends $x$ to the tail tuple $u$. This assignment is itself additive and respects scaling through $\sigma$.

Source: Mathlib, [`MultilinearMap.curryLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/Curry.lean#L74 "MultilinearMap.curryLeft").
