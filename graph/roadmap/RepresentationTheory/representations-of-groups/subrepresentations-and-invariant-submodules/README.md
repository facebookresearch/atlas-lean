# Subrepresentations and invariant submodules

A subrepresentation of a monoid representation over a semiring is a submodule of its representation space such that for every monoid element the corresponding linear endomorphism takes its members back into that submodule.

## Idea

This closure lets the original action be restricted to a smaller space without projecting any vector back into it.

## Statements

- [A module closed under a monoid action](a-module-closed-under-a-monoid-action.md) (`Subrepresentation`)

## In Mathlib

- [The sublattice of all submodules invariant under the operators of a representation (`Representation.invtSubmodule`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Submodule.lean#L25 "Representation.invtSubmodule").
