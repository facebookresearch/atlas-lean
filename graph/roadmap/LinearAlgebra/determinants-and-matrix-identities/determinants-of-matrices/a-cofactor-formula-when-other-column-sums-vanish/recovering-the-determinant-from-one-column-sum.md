# Recovering the determinant from one column sum

Let $M$ be a square matrix over a commutative ring with rows and columns numbered from $0$ to a natural number $n$. Fix a column $j$ and suppose that every other column sums to zero. For any row $i$, the determinant of $M$ equals $(-1)^{i+j}$ times the sum of column $j$ times the determinant of the submatrix obtained by deleting row $i$ and column $j$.

Source: Mathlib, [`Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Misc.lean#L73 "Matrix.det_eq_sum_column_mul_submatrix_succAbove_succAbove_det").
