# Saturated submonoids

Let $M$ be a set with a binary multiplication and a two-sided identity $1$; the multiplication need not be associative. A saturated submonoid consists of a subset $S$ containing $1$ and closed under products, with the additional property that $xy\in S$ forces both $x\in S$ and $y\in S$. Its multiplication and identity are inherited from $M$.

## Idea

In a commutative monoid, to saturate a given submonoid one can collect the divisors of its elements. This describes the enlargement without having to enumerate all saturated submonoids.

Sources:

- [Mathlib, `SaturatedSubmonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Saturation.lean#L100 "SaturatedSubmonoid").
- [Mathlib, `Submonoid.mem_saturation_iff_exists_dvd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Saturation.lean#L263 "Submonoid.mem_saturation_iff_exists_dvd").

## Statements

- [Submonoids closed under taking both factors](submonoids-closed-under-taking-both-factors.md)
- [Divisors describe commutative saturation](divisors-describe-commutative-saturation.md) — This computes the smallest submonoid with the defining factor-closure property when multiplication commutes.
