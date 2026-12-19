# The generic matrix of indeterminates

Over a commutative semiring, the generic matrix with row type $I$ and column type $J$ has entries in the polynomial semiring with variables indexed by $I\times J$. Its $(i,j)$ entry is the variable indexed by $(i,j)$.

## Idea

Evaluating each variable at the corresponding entry of a concrete matrix specializes the generic matrix to that matrix, without any relation among its entries in advance.

## Statements

- [A separate variable for every entry](a-separate-variable-for-every-entry.md)

## In Mathlib

- [`Polynomial.natDegree_det_X_add_C_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Polynomial.lean#L39 "Polynomial.natDegree_det_X_add_C_le"): Bounding the degree of a determinant with affine polynomial entries.
