# Partial isomorphisms of first-order structures

A partial isomorphism between structures $M$ and $N$ for a language $L$ chooses a substructure of $M$, a substructure of $N$, and an $L$-isomorphism between them: a bijection commuting with the interpreted functions and preserving and reflecting the interpreted relations.

## Idea

A back-and-forth construction enlarges a partial isomorphism alternately on the domain and the range. In countably generated structures, if every finitely generated partial isomorphism extends to include any prescribed element on either side, one can extend a given such map to an isomorphism of the whole structures.

## Statements

- [An isomorphism between two substructures (`FirstOrder.Language.PartialEquiv`)](an-isomorphism-between-two-substructures.md).

## In Mathlib

- [Extending a finitely generated partial isomorphism between countably generated structures](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/PartialEquiv.lean#L498 "FirstOrder.Language.equiv_between_cg").
