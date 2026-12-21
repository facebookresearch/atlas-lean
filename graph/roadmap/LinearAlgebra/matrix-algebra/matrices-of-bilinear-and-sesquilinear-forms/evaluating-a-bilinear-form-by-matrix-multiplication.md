# Evaluating a bilinear form by matrix multiplication

Let $R$ be a commutative semiring with identity and $I$ a finite set with decidable equality. Let $A=(a_{ij})_{i,j\in I}$ be a matrix over $R$. Write $B_A$ for the bilinear form on $R^I$ whose values on the coordinate vectors satisfy $B_A(e_i,e_j)=a_{ij}$, where $e_i$ has a $1$ at $i$ and zeros elsewhere.

For every $x,y\in R^I$,

$$
B_A(x,y)=x\cdot(Ay).
$$

Here $(Ay)_i=\sum_{j\in I}a_{ij}y_j$ and $x\cdot z=\sum_{i\in I}x_i z_i$ for $z\in R^I$. No symmetry of $A$ is assumed. For $I=\varnothing$ both sides are zero.

## Sources

- Mathlib, [`Matrix.toBilin'_apply'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/BilinearForm.lean#L104-L105), with the [matrix correspondence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/BilinearForm.lean#L85-L93), [coordinate vectors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/BilinearForm.lean#L107-L110), [dot product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L76-L77) and [matrix action](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L719-L720).
