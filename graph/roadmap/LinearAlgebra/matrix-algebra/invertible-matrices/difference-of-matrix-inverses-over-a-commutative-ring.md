# Difference of matrix inverses over a commutative ring

Let $R$ be a commutative ring with identity and let $I$ be a finite
index set with decidable equality. For a square matrix over $R$ indexed
by $I$, use its two-sided inverse if it is invertible and the zero
matrix otherwise.

Let $A,B$ be two such matrices. Suppose $A$ is invertible if and only
if $B$ is invertible. Then

$$
A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}.
$$

The hypothesis allows both matrices to be noninvertible. In that case
both sides are zero. The identity also includes the empty index set,
for which there is only one square matrix.

## Sources

- Mathlib, [`Matrix.inv_sub_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L649-L652) and the [matrix inverse convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L166-L174).
