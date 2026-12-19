# Matrix units as a basis

For a matrix space over a semiring with finitely many rows and columns, the standard basis is indexed by pairs $(i,j)$. Its vector at $(i,j)$ is the matrix with one at that entry and zero elsewhere.

## Idea

Each entry can be recovered without inspecting the others: it is the coefficient of the unit supported at that position.

## Statements

- [One coordinate for every row–column pair](one-coordinate-for-every-row-column-pair.md) (`Matrix.stdBasis`)

## In Mathlib

- [A matrix with a single specified entry (`Matrix.single`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Basis.lean#L34 "Matrix.single").
- [Finite dimensionality of matrices over a field on finite indices (`Matrix.finiteDimensional`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/FiniteDimensional.lean#L40 "Matrix.finiteDimensional").
