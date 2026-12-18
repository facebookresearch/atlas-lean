# Expansion of a determinant along a column

For $n\ge 0$ let $A$ be a square matrix over a commutative ring with identity, indexed by $0,\ldots,n$. Fix any column $j$. Write $A^{(i,j)}$ for the submatrix with row $i$ and column $j$ removed, keeping the other indices in order. Then

$$
\det A=\sum_{i=0}^{n}(-1)^{i+j} A_{ij}\det A^{(i,j)}.
$$

## Sources

- Mathlib, [`Matrix.det_succ_column`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L814-L819), with [`Fin.succAbove`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/SuccPred.lean#L496-L498) for the remaining indices.
