# Clifford algebras

For a quadratic form $Q$ on a module $M$ over a commutative ring $R$, the Clifford algebra is generated over $R$ by a linear copy map $i:M\to C$, subject to the relations $i(v)^2=Q(v)1$ for all $v$. Equivalently it is the quotient of the tensor algebra by these relations.

## Idea

A product of two copies of a vector is replaced by a scalar. This permits simplification of words without requiring the generating vectors to commute.

## Statements

- [The algebra presented by a quadratic form](the-algebra-presented-by-a-quadratic-form.md) (`CliffordAlgebra`)

## In Mathlib

- [The Clifford algebra as a functor of quadratic modules (`QuadraticModuleCat.cliffordAlgebra`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/CategoryTheory.lean#L31 "QuadraticModuleCat.cliffordAlgebra").
- [Identifying the Clifford algebra on the zero module with the coefficient ring (`CliffordAlgebraRing.equiv`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/Equivs.lean#L105 "CliffordAlgebraRing.equiv").
- [Evaluating Clifford words recursively from the right (`CliffordAlgebra.foldr`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/Fold.lean#L51 "CliffordAlgebra.foldr").
- [Detecting when a generating vector is invertible (`CliffordAlgebra.isUnit_ι_iff`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/CliffordAlgebra/Inversion.lean#L72 "CliffordAlgebra.isUnit_ι_iff").
