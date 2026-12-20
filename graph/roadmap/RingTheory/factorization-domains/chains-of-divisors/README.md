# Chains of divisors

Let $M$ be a commutative monoid with zero in which nonzero factors cancel. Write $A$ for its monoid of associate classes, ordered by divisibility. Let $p\in A$ be prime and let $n$ be a positive integer. There are classes $c_0,\ldots,c_n$ in strictly increasing divisibility order, with $c_1=p$, such that for every $r\in A$,

$$r\mid p^n\quad\Longleftrightarrow\quad r=c_i\text{ for some }0\le i\le n.$$

Thus the enumeration has $n+1$ entries and accounts for every divisor class, not just a selection of comparable ones.

## Idea

Up to associates the divisors of a single prime power are ordered by exponent. Atoms and lengths of these chains keep track of primes and multiplicities under an order isomorphism.

Related reading: [Prime elements in a commutative monoid with zero](../../../Algebra/divisibility-and-gcd/prime-elements.md).

## Statements

- [The divisors of a positive power of a prime form an exhaustive chain](prime-power-interval.md)
- [Nonzero atoms of the divisibility order are exactly the irreducibles](atoms-and-irreducibles.md)
- [Recovering an element from an exhaustive chain of divisor classes](recovering-the-power.md)
- [Order isomorphisms of divisor intervals carry prime factors to primes](transport-of-prime-factors.md)
- [An order isomorphism preserves the multiplicity of a prime factor](transport-of-multiplicity.md)

## Sources

- C. D. Godsil, [*An Introduction to the Moebius Function*](https://arxiv.org/pdf/1803.06664v1), arXiv:1803.06664v1 (2018), §§2–3, pp. 4–5.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.1, p. 2.
