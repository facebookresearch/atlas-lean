# Writing the gcd of a finite family as a linear combination

Let $R$ be a commutative Bézout ring with identity, equipped with a normalized gcd structure on its multiplicative monoid with zero. Thus the gcd has a specified representative, not merely an associate class. For a finite subset $S$ of any set $J$ and any $a:J\to R$, there exists a function $c:J\to R$ such that

$$\gcd_{j\in S} a(j)=\sum_{j\in S}a(j)c(j).$$

For $S=\varnothing$, the finite gcd and the sum both mean zero.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), Exercise 1.23, p. 12, for a finite list of integers with their nonnegative gcd. The general coefficient ring, index set and empty-family convention are from the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.gcd_eq_sum_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L232 "Finset.gcd_eq_sum_mul").
