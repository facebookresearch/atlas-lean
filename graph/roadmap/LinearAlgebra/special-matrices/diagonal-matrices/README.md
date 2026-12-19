# Diagonal matrices

Given a type with decidable equality, an entry type with zero, and a family of entries $v_i$, its diagonal matrix has entry $v_i$ at $(i,i)$ and zero at distinct row and column indices.

## Idea

Diagonal matrices retain one parameter per index rather than one per pair. The definition itself does not require finitely many indices.

## Statements

- [Putting a family on the diagonal](putting-a-family-on-the-diagonal.md) (`Matrix.diagonal`)

## In Mathlib

- [The linear operator associated with a diagonal matrix (`Matrix.diagonal_toLin'`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Diagonal.lean#L45 "Matrix.diagonal_toLin'").
- [Testing the off-diagonal entries for zero (`Matrix.IsDiag`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/IsDiag.lean#L40 "Matrix.IsDiag").
