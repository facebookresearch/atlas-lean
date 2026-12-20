# Invertible matrices as linear equivalences

Let $I$ be a finite index type with decidable equality, $R$ a commutative ring, and $A$ an invertible $I$-by-$I$ matrix over $R$. The associated $R$-linear equivalence of $R^I$ with itself acts by multiplying a column by $A$; the inverse acts by multiplying by the inverse matrix.

## Idea

Matrix inversion and composition of coordinate changes express the same reversible operation: undo the change in coordinates by applying the inverse matrix to the resulting column.

## Statements

- [The coordinate-space automorphism of an invertible matrix](the-coordinate-space-automorphism-of-an-invertib.md)

## In Mathlib

- [`Matrix.invOf_mul_cancel_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Invertible.lean#L41 "Matrix.invOf_mul_cancel_left"): multiplying a rectangular matrix on the left by an invertible square matrix and then its inverse recovers the original matrix.
