# The matrix action on module-valued columns

For a ring $R$, a left $R$-module $M$ and a finite index type with decidable equality, the action of a square matrix $A$ on an $M$-valued column $v$ has coordinate $i$ equal to $\sum_j A_{ij}\,v_j$, with multiplication here the scalar action on $M$.

## Idea

The entries of the column need not multiply one another. Each row only asks for scalar multiplication and addition in the target module.

## Statements

- [A row computes one coordinate of the action](a-row-computes-one-coordinate-of-the-action.md) (`Matrix.Module.smul_def`)
- [A coordinate vector selects a matrix column](a-coordinate-vector-selects-a-matrix-column.md) (`Matrix.mulVec_single_one`)

## In Mathlib

- [`dotProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L76 "dotProduct"): summing the products along a matched pair of coordinates.
- [`Matrix.smul_eq_mulVec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Action.lean#L38 "Matrix.smul_eq_mulVec"): the matrix action expressed as multiplication of a scalar-valued column.
- [`mulLeftLinearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Bilinear.lean#L36 "mulLeftLinearMap"): bundling multiplication by a fixed matrix as a linear map.
