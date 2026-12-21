# Nonzero atoms of the divisibility order are exactly the irreducibles

Let $M$ be a commutative monoid with zero in which nonzero factors cancel. Write $A$ for its monoid of associate classes, ordered by divisibility. For any nonzero $a\in A$, the following are equivalent:

- $a$ is an atom of the order: $a\ne1$ and each class strictly below $a$ is $1$.
- $a$ is irreducible: $a$ is not a unit and in each factorization $a=bc$ in $A$, at least one factor is a unit.

The least class for divisibility is $1$, not $0$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.1, p. 2, Theorem 1.2 and the subsequent discussion of primes and composites, for divisors up to sign and factorizations of positive integers. The pinned equivalence does not assume unique factorization.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Associates.isAtom_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/ChainOfDivisors.lean#L43 "Associates.isAtom_iff").
