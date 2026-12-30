# Characteristic polynomial of a square matrix

Let $R$ be a commutative ring with identity and let $A$ be a matrix over $R$ whose rows and columns are indexed by the same finite set $S$ with decidable equality. View each entry of $A$ as a constant polynomial in the indeterminate $X$. The **characteristic polynomial** of $A$ is

$$
\chi_A(X)=\det(XI_S-A)\in R[X],
$$

where $I_S$ is the identity matrix on $S$. For $S=\varnothing$ the determinant is the empty product $1$.

## Sources

- Mathlib, [`Matrix.charpoly`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L140-L141 "Matrix.charpoly"), with [`Matrix.charmatrix`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L49-L50 "Matrix.charmatrix") and the empty case [`Matrix.charpoly_isEmpty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean#L151-L152 "Matrix.charpoly_isEmpty").
