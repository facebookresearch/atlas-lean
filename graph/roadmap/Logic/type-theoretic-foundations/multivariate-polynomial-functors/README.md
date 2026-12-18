# Multivariate polynomial functors

For a natural number $n$, an $n$-variable polynomial functor is specified by a type $A$ of shapes and, for each shape $a$, an $n$-tuple of types of positions. The shapes and all position types lie in the same universe.

## Idea

Think of the variables as colours. Once the shape is fixed, a position of colour $i$ can be filled only by an element of the input type of colour $i$.

## Statements

- [Shapes and positions in several variables](shapes-and-positions-in-several-variables.md) (`MvPFunctor`).

## In Mathlib

- [Evaluating the polynomial by filling the positions of a chosen shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PFunctor/Multivariate/Basic.lean#L47 "MvPFunctor.Obj").
- [Encoding the input types as a family indexed by the $n$ coordinates](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/TypeVec.lean#L38 "TypeVec").
- [Polynomial data in one variable: one position type for each shape](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/PFunctor/Univariate/Basic.lean#L35 "PFunctor").
