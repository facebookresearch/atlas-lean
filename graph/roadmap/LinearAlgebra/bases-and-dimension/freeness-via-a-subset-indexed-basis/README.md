# Freeness via a subset-indexed basis

A module over a semiring is free if and only if there is a subset of its underlying set that can serve as the index set of a basis of the module.

## Idea

The index labels need not come from a separate type. Starting with any basis, one can instead index by its range in the module.

## Statements

- [Testing freeness with a basis indexed by a subset](testing-freeness-with-a-basis-indexed-by-a-subse.md) (`Module.free_iff_set`)

## In Mathlib

- [`Module.Finite.of_basis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/Finite/Basic.lean#L38 "Module.Finite.of_basis"): finite generation from a basis with finitely many indices.
- [`Module.Free.linearMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FreeModule/Finite/Matrix.lean#L45 "Module.Free.linearMap"): freeness of the module of linear maps from a finite free module into a free module.
