# Cramer's rule

Let $R$ be a commutative ring, $n$ a finite index set, $A$ an $n\times n$ matrix over $R$ and $b\in R^n$. Let $c\in R^n$ have entries $c_i=\det A_i$, where $A_i$ is $A$ with its column $i$ replaced by $b$. Then

$$
A\,c=(\det A)\,b .
$$

## Sources

- [Mathlib, `Matrix.mulVec_cramer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Adjugate.lean#L283 "Matrix.mulVec_cramer"), with the entries of [`Matrix.cramer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Adjugate.lean#L96 "Matrix.cramer_apply").
