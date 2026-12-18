# Substructures of a first-order structure

In a structure for a first-order language, a substructure consists of a subset of the carrier closed under every interpreted function symbol: applying the function to a tuple from the subset gives an element of the subset.

## Idea

In particular the subset must contain the interpretations of constants. There is no extra closure test for relation symbols.

## Statements

- [Closure under interpreted functions](closure-under-interpreted-functions.md) (`FirstOrder.Language.Substructure`).

## In Mathlib

- [Finite generation means being the closure of a finite set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/FinitelyGenerated.lean#L48 "FirstOrder.Language.Substructure.FG").
