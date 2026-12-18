# Powers equal to one in torsion-free monoids

Let $M$ be a torsion-free monoid, meaning that commuting elements with equal $k$th powers agree for every positive integer $k$. For $a\in M$ and a nonnegative integer $n$, one has $a^n=1$ if and only if $a=1$ or $n=0$.

## Idea

The exponent zero is an explicit part of the equivalence. It does not distinguish the identity from the other monoid elements.

Source: [Mathlib, `pow_eq_one_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Torsion.lean#L52 "pow_eq_one_iff").

## Statements

- [When a power is the identity](when-a-power-is-the-identity.md)
- [Torsion-free products of monoids](torsion-free-products-of-monoids.md)

## In Mathlib

- [Checking uniqueness of nonzero roots in a reduced monoid with zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Torsion.lean#L29 "HasUniqueRoots.mk'")
