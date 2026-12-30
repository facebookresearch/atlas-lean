# The coordinate matrix of a vector family

Given a basis $(b_i)$ of a module over a commutative semiring and an indexed family $(v_j)$ in that module, the coordinate matrix has entry $(i,j)$ equal to the $i$th basis coefficient of $v_j$.

## Idea

For a second basis the same array is a change-of-basis matrix. For a dependent family the definition still makes sense, though the array need not be invertible.

## Statements

- [Putting each vector's coordinates in a column](putting-each-vector-s-coordinates-in-a-column.md) (`Module.Basis.toMatrix`)
- [Inverting a change of basis matrix](inverting-a-change-of-basis-matrix.md)

## In Mathlib

- [`LinearMap.toMatrix_transpose`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Dual.lean#L32 "LinearMap.toMatrix_transpose"): transposing the coordinate matrix for the dual map.
- [`Matrix.mulVecBilin`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L112 "Matrix.mulVecBilin"): the bilinear matrix–column action underlying coordinate formulas.
