# Conjugacy in a monoid

For elements $a,b$ of a monoid $M$, say that $a$ is conjugate to $b$ if some unit $u$ of $M$ satisfies $ua=bu$. Here a unit is an element with a two-sided multiplicative inverse; $a$ and $b$ themselves need not be units.

## Idea

The element that intertwines $a$ and $b$ must be invertible. In a commutative monoid the equation then reads $au=bu$, so cancelling the unit makes conjugacy reduce to equality.

Sources:

- Main statement: Mathlib, [IsConj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Conj.lean#L32 "IsConj").
- Idea: Mathlib, [isConj_iff_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Conj.lean#L56 "isConj_iff_eq").

## Statements

- [Conjugate elements of a monoid](unit-witness.md) — `IsConj`.
- [The set of monoid conjugacy classes](quotient-by-conjugacy.md) — forms the quotient set for the relation in the main definition.

## In Mathlib

- [Enumerating the conjugates of a given element in a finite monoid with decidable conjugacy](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/ConjFinite.lean#L35 "conjugatesOf.fintype")
