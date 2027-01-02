# Inverse of a reindexed square matrix

Let $R$ be a commutative ring with identity and let $I$ and $J$ be finite index sets with decidable equality. Let $A$ be a square matrix over $R$ indexed by $I$, and let $e,f\colon J\to I$ be bijections. Write $A_{e,f}$ for the square matrix indexed by $J$ with entries

$$
(A_{e,f})_{ij}=A_{e(i)\,f(j)}.
$$

Then

$$
(A_{e,f})^{-1}=(A^{-1})_{f,e}.
$$

On the right the two bijections change places. The [inverse](inv.md) of a matrix whose determinant is not a unit is taken to be the zero matrix, and then both sides are zero.

## Sources

- Pinned Mathlib: [Matrix.inv_submatrix_equiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L734 "Matrix.inv_submatrix_equiv").
