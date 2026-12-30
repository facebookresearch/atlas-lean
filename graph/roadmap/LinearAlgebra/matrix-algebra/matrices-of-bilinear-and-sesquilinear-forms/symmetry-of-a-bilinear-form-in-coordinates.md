# Symmetry of a bilinear form in coordinates

Let $R$ be a commutative semiring with identity, $I$ a finite set with decidable equality and $A=(a_{ij})_{i,j\in I}$ a matrix over $R$. For $x,y\in R^I$ let $B_A(x,y)=\sum_{i\in I}\sum_{j\in I}x_i a_{ij}y_j$.

The form $B_A$ is symmetric if and only if $A$ is symmetric. Explicitly,

$$
\bigl(\forall x,y\in R^I,\ B_A(x,y)=B_A(y,x)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall i,j\in I,\ a_{ij}=a_{ji}\bigr).
$$

If $I$ is empty, the form is zero and both conditions hold.

## Sources

- Mathlib, [`Matrix.isSymm_toBilin'_iff_isSymm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/BilinearForm.lean#L304-L305), with the [coordinate formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/BilinearForm.lean#L99-L102) and the symmetry conventions for [forms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/BilinearForm/Properties.lean#L87-L93) and [matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Symmetric.lean#L31-L34).
