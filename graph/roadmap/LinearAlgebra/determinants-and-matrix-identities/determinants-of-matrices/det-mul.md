# Determinant of a matrix product

Let $A$ and $B$ be square matrices over a commutative ring $R$ with identity, both indexed by the same finite set $S$ with decidable equality. Then

$$
\det(AB)=\det(A)\det(B).
$$

Neither factor needs to be invertible. If $S$ is empty, each of the three determinants is $1$.

## Sources

- Mathlib, [`Matrix.det_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L140 "Matrix.det_mul") and [`Matrix.det_isEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L96 "Matrix.det_isEmpty").
