# Powers equal to one in torsion-free monoids

Let $M$ be a torsion-free monoid, meaning that commuting elements with equal $k$th powers agree for every positive integer $k$. For $a\in M$ and a nonnegative integer $n$, one has $a^n=1$ if and only if $a=1$ or $n=0$.

## Idea

For $n>0$, compare $a$ with $1$: they commute, and if $a^n=1$ then $a^n=1^n$, so torsion-freeness forces $a=1$.

Sources:

- [Mathlib, `pow_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Torsion.lean#L52 "pow_eq_one_iff").
- [Mathlib, `pow_eq_one_iff_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Torsion.lean#L47 "pow_eq_one_iff_left").

## Statements

- [When a power is the identity](when-a-power-is-the-identity.md)
- [Torsion-free products of monoids](torsion-free-products-of-monoids.md) — This supplies a family of examples for the criterion: in a product of torsion-free monoids, only the identity tuple can have a positive power equal to one.

## In Mathlib

- [Testing uniqueness of roots on the nonzero elements of a reduced commutative monoid with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Torsion.lean#L29 "HasUniqueRoots.mk'")
