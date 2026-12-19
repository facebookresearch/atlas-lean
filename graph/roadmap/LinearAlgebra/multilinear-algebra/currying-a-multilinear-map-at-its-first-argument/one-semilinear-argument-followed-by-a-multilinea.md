# One semilinear argument followed by a multilinear map

Let $R$ be a semiring, $S$ a commutative semiring, and $\sigma:R\to S$ a semiring homomorphism. For a map semilinear in each of $n+1$ module arguments with respect to $\sigma$, left currying produces a $\sigma$-semilinear map from the first factor to the module of $n$-argument maps. Evaluating at $x$ and then a tail tuple gives the original value on their concatenation.

Source: Mathlib, [`MultilinearMap.curryLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Multilinear/Curry.lean#L74 "MultilinearMap.curryLeft").
