# Finite generation and finite dimension of subspaces

For a submodule of a vector space over a division ring, being finitely generated is equivalent to being finite-dimensional as a vector space in its own right.

## Idea

Three vectors may span a plane even when one is a sum of the other two. Discarding that redundant generator leaves a basis but does not change the subspace.

## Statements

- [Finite generation and finite dimension](finite-generation-and-finite-dimension.md) (`Submodule.fg_iff_finiteDimensional`)

## In Mathlib

- [Bounding the size of an independent family by finite rank (`LinearIndependent.cardinalMk_le_finrank`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Finite.lean#L157 "LinearIndependent.cardinalMk_le_finrank").
- [The natural-number rank obtained from cardinal rank (`Module.finrank`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L61 "Module.finrank").
