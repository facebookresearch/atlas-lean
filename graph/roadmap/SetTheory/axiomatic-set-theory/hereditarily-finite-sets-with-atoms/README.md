# Hereditarily finite sets with atoms

Fix a type $A$ of atoms. The hereditarily finite objects over $A$ are equivalence classes of expressions built from atoms and finite lists of such expressions. Atoms are identified exactly when their labels agree, never with lists. Two list expressions are identified exactly when each entry of either is equivalent to an entry of the other.

## Idea

A list containing two copies of an atom represents the same set as a list containing one copy. But the atom itself and the list containing just that atom remain distinct.

## Statements

- [Finite sets with atoms as a quotient of nested lists (`Finsets`)](finite-sets-with-atoms-as-a-quotient-of-nested-l.md).

## In Mathlib

- [The nested-list representations before taking the quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Lists.lean#L69 "Lists").
- [The recursive equivalence that forgets order and repetitions in a list](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Lists.lean#L122 "Lists.Equiv").
