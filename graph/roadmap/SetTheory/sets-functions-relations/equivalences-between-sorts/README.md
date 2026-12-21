# Equivalences between sorts

An equivalence between sorts $A,B$ consists of a forward function and a backward function such that applying them in either order gives back the original element of the corresponding sort.

## Idea

With a forward map and inverse at hand, an element can be transported in either direction. For a permutation this means one can undo the reordering without guessing its input.

## Statements

- [Definition of equivalences between sorts (`Equiv`)](definition-of-equivalences-between-sorts.md).

## In Mathlib

- [Combining equivalences on complementary predicate pieces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Basic.lean#L57 "Equiv.subtypeCongr").
- [Boolean negation as a self-equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Bool.lean#L23 "Equiv.boolNot").
