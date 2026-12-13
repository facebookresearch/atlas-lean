# Unique factorization tested by products of primes

Let $M$ be a commutative monoid with zero in which nonzero factors can be cancelled. It has unique factorization if and only if, for every $a\in M$ other than zero, there is a finite multiset of prime elements whose product is associated to $a$. Associated elements differ by a unit factor. The quantifier includes units; the empty multiset has product $1$.

## Sources

- Andreas Gathmann, [*Commutative Algebra*](https://agag-gathmann.math.rptu.de/class/commalg-2013/commalg-2013.pdf), TU Kaiserslautern course notes, 2013/14, Proposition and Definition 8.1(a)–(b), p. 69, for integral domains and nonzero nonunits. The pinned criterion uses products up to a unit and applies to multiplicative monoids.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.iff_exists_prime_factors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Basic.lean#L374 "UniqueFactorizationMonoid.iff_exists_prime_factors").
