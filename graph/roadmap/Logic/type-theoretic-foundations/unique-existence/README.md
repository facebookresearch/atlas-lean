# Unique existence

For a predicate $P$ on a type $A$, unique existence means there is an $x$ in $A$ satisfying $P$ such that every $y$ satisfying $P$ equals $x$.

## Idea

Finding a witness settles existence but not uniqueness: the comparison must work for every other witness.

## Statements

- [A predicate with exactly one witness](a-predicate-with-exactly-one-witness.md) (`ExistsUnique`).

## In Mathlib

- [A unique-element structure chooses a default element and identifies every element with it](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Unique.lean#L55 "Unique").
- [The subtype of witnesses admits a unique-element structure exactly when the predicate has a unique witness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Unique.lean#L65 "unique_subtype_iff_existsUnique").
- [An empty type rules out every proposed witness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/IsEmpty/Defs.lean#L30 "IsEmpty").
- [Existence for the always-true predicate is nonemptiness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Nonempty.lean#L41 "exists_true_iff_nonempty").
- [Quantifying over witnesses together with proofs of a predicate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Subtype.lean#L55 "Subtype.exists'").
