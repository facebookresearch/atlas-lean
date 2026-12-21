# Unique existence

For a predicate $P$ on a sort $A$, unique existence means there is an $x$ in $A$ satisfying $P$ such that every $y$ satisfying $P$ equals $x$.

## Idea

Among the natural numbers, zero is the unique solution of $x+1=1$. By contrast, $x<2$ has witnesses but no unique witness: both zero and one qualify.

## Statements

- [A predicate with exactly one witness](a-predicate-with-exactly-one-witness.md) (`ExistsUnique`).

## In Mathlib

- [A unique-element structure chooses a default element and identifies every element with it](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Unique.lean#L55 "Unique").
- [The subtype of witnesses admits a unique-element structure exactly when the predicate has a unique witness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Unique.lean#L65 "unique_subtype_iff_existsUnique").
- [Existence and equality of any two witnesses imply unique existence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/ExistsUnique.lean#L85 "existsUnique_of_exists_of_unique").
