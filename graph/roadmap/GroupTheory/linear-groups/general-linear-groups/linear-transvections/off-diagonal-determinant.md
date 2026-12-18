# A transvection matrix with distinct indices has determinant one

Let $R$ be a commutative ring, $I$ a finite index set with decidable equality, $i,j\in I$ distinct, and $c\in R$. Add $c$ to entry $(i,j)$ of the identity matrix and leave every other entry unchanged. The determinant of the resulting matrix is one, including when $c=0$.

Source: Mathlib, [Matrix.det_transvection_of_ne](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Transvection.lean#L133 "Matrix.det_transvection_of_ne").
