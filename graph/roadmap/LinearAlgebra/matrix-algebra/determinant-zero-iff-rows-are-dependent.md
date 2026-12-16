# A determinant vanishes exactly when the rows are linearly dependent

Let $A$ be a commutative ring without zero divisors and with $1\ne0$ (an integral domain), $n$ a finite index set, and $M$ an $n\times n$ matrix over $A$. There is a nonzero row vector $v\in A^n$ with $vM=0$ if and only if $\det M=0$.

## Sources

- [Mathlib, `Matrix.exists_vecMul_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLinearEquiv.lean#L162 "Matrix.exists_vecMul_eq_zero_iff").
