# The generic matrix of indeterminates

Over a commutative semiring, the generic matrix with row type $I$ and column type $J$ has entries in the polynomial semiring with variables indexed by $I\times J$. Its $(i,j)$ entry is the variable indexed by $(i,j)$.

## Idea

Evaluating each variable at the corresponding entry of a concrete matrix specializes the generic matrix to that matrix, without any relation among its entries in advance.

## Statements

- [A separate variable for every entry](a-separate-variable-for-every-entry.md)

## In Mathlib

- [`Matrix.mvPolynomialX_map_eval₂`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/MvPolynomial.lean#L49 "Matrix.mvPolynomialX_map_eval₂"): given a homomorphism of commutative semirings, substituting the entries of any matrix over the target semiring for the variables gives back that matrix.
- [`Matrix.det_mvPolynomialX_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/MvPolynomial.lean#L70 "Matrix.det_mvPolynomialX_ne_zero"): the determinant of a finite square generic matrix over a nontrivial commutative ring is a nonzero polynomial.
- [`Matrix.eval_det_mvPolynomialX`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/MvPolynomial.lean#L79 "Matrix.eval_det_mvPolynomialX"): for a finite square matrix over a commutative ring, evaluating the generic determinant at its entries gives its determinant.
