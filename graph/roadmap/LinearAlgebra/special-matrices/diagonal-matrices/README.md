# Diagonal matrices

Let $I$ be the row and column index type, with a way to decide whether two indices are equal, let $A$ be a type with a specified zero, and let $v:I\to A$ be a family of entries. Its diagonal matrix has entry $v(i)$ at $(i,i)$ for each $i\in I$ and entry zero at $(i,j)$ when $i,j\in I$ are distinct.

## Idea

Diagonal matrices retain one parameter per index rather than one per pair. The definition itself does not require finitely many indices.

## Statements

- [Putting a family on the diagonal](putting-a-family-on-the-diagonal.md) (`Matrix.diagonal`)

## In Mathlib

- [`Matrix.diagonal_toLin'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Diagonal.lean#L45 "Matrix.diagonal_toLin'"): the linear operator associated with a diagonal matrix.
- [`Matrix.IsDiag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/IsDiag.lean#L40 "Matrix.IsDiag"): testing the off-diagonal entries for zero.
