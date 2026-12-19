# Special linear groups

Let $R$ be a commutative ring and $I$ a finite index set with decidable equality. The special linear group $\mathrm{SL}_I(R)$ consists of the $I$-by-$I$ matrices $A$ over $R$ such that $\det A=1$. This includes the empty index set, for which the empty determinant is one. The operation is matrix multiplication, with identity matrix as identity; the inverse is the adjugate.

## Idea

The determinant is a homomorphism on the invertible matrices. Asking for determinant one picks out its kernel, which explains why conjugating a special linear matrix by any invertible matrix leaves it in the special linear group.

Source: Mathlib, [the determinant-one subgroup is the determinant kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/Defs.lean#L425 "Matrix.SpecialLinearGroup.range_toGL_eq_ker_det").

## Statements

- [Determinant-one matrices](determinant-one-matrices.md) — `Matrix.SpecialLinearGroup`.
- [Determinant-one linear automorphisms of a module](determinant-one-automorphisms.md) — gives the basis-free version for a module $V$; for $V=R^I$ it recovers the matrix group via [the coordinate isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SpecialLinearGroup.lean#L299 "Matrix.SpecialLinearGroup.toLin'_equiv").

## In Mathlib

- [Multiplication of determinant-one matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L120 "Matrix.SpecialLinearGroup.hasMul")
- [The identity matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L123 "Matrix.SpecialLinearGroup.hasOne")
- [Inversion by the adjugate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L117 "Matrix.SpecialLinearGroup.hasInv")
