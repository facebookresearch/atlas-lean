# A chosen inverse for a fixed element

Let $M$ be a set with a multiplication and a distinguished element $1$, and fix $a\in M$. Invertibility data for $a$ consist of a chosen element $b\in M$ together with the two equations $ba=1$ and $ab=1$. This definition does not require associativity or identity laws.

## Idea

Choosing an inverse might appear to add a choice to the mathematics. In a monoid associativity forces any two such choices to agree, so an element admits at most one record of this kind.

Sources:

- [Mathlib, `Invertible`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Invertible/Defs.lean#L86 "Invertible").
- [Mathlib, `Invertible.subsingleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Invertible/Defs.lean#L167 "Invertible.subsingleton").

## Statements

- [Two-sided inverse data for a specified element](two-sided-inverse-data-for-a-specified-element.md)
- [Uniqueness of inverse data in a monoid](uniqueness-of-inverse-data-in-a-monoid.md) — This shows that once the operations satisfy the monoid laws, the inverse stored in the defining data is uniquely determined.
