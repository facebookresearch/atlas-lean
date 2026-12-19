# Nonzero elements are exactly the units in a group with zero

In a group with zero $G$, an element $a\in G$ is a unit if and only if $a\ne0$. Here $0$ is absorbing and distinct from $1$, every nonzero element has a two-sided inverse, and a unit is an element having such an inverse.

## Idea

For a nonzero $a$, its existing group inverse furnishes the inverse data. At zero the same argument breaks down: multiplying zero by any element gives zero, not the identity.

Sources:

- [Mathlib, `isUnit_iff_ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L266 "isUnit_iff_ne_zero").
- [Mathlib, `Units.mk0`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L213 "Units.mk0").
- [Mathlib, `IsUnit.ne_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Units/Basic.lean#L55 "IsUnit.ne_zero").

## Statements

- [The nonvanishing criterion for units in a group with zero](the-nonvanishing-criterion-for-units-in-a-group.md)
- [Units cannot vanish in a nontrivial monoid with zero](units-cannot-vanish-in-a-nontrivial-monoid-with.md) — This keeps the necessity of nonvanishing while weakening the ambient hypothesis from a group with zero to a nontrivial monoid with zero.

## In Mathlib

- [Obtaining inverse data from nonvanishing in a group with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Invertible.lean#L53 "invertibleOfNonzero")
