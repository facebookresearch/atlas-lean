# Conjugacy invariance of parabolicity

Let $g,h$ be invertible two-by-two matrices over a commutative ring $R$. Call a matrix $A$ parabolic if it is not a scalar matrix and $(\operatorname{tr}A)^2-4\det A=0$. Then $ghg^{-1}$ is parabolic if and only if $h$ is parabolic.

## Idea

A scalar matrix is unchanged by any change of basis. For the other test, use the characteristic polynomial: conjugation preserves it, so it also preserves its discriminant. These two tests avoid comparing the individual entries of the conjugates.

Source: Mathlib, [the two conjugacy tests](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean#L44 "Matrix.isParabolic_conj_iff").

## Statements

- [Parabolicity is invariant under conjugation](parabolic-conjugacy.md) — `Matrix.GeneralLinearGroup.isParabolic_conj_iff`.

## In Mathlib

- [The fixed-point polynomial of an invertible two-by-two matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/GeneralLinearGroup/FinTwo.lean#L243 "Matrix.GeneralLinearGroup.fixpointPolynomial")
