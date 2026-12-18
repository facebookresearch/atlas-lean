# Special linear groups

Let $R$ be a commutative ring and $I$ a finite index set with decidable equality. The special linear group $\mathrm{SL}_I(R)$ consists of the $I$-by-$I$ matrices $A$ over $R$ such that $\det A=1$. This includes the empty index set, for which the empty determinant is one. The operation is matrix multiplication, with identity matrix as identity; the inverse is the adjugate.

## Idea

In matrix form the condition is on a single scalar, the determinant. The module formulation avoids choosing a basis.

## Statements

- [Determinant-one matrices](determinant-one-matrices.md) — `Matrix.SpecialLinearGroup`.
- [Determinant-one linear automorphisms of a module](determinant-one-automorphisms.md)

## In Mathlib

- [Multiplication of determinant-one matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L120 "Matrix.SpecialLinearGroup.hasMul")
- [The identity matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L123 "Matrix.SpecialLinearGroup.hasOne")
- [Inversion by the adjugate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L117 "Matrix.SpecialLinearGroup.hasInv")
