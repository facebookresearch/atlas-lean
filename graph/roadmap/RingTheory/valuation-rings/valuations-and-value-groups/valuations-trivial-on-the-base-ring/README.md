# Valuations trivial on the base ring

Let $A$ be a commutative semiring, $B$ a unital ring with an $A$-algebra structure, and $\iota:A\to B$ its structure map. Suppose $v$ is a multiplicative nonarchimedean valuation on $B$ with values in a linearly ordered commutative monoid with zero. The valuation is **trivial on $A$** if

$$v(\iota(a))=1\qquad\text{for every }a\in A\text{ with }a\ne0.$$

The test is on elements nonzero in the base. It does not require $v$ to take value one on every nonzero element of $B$, or require the target to be a group.

## Idea

Triviality on the base means that its nonzero scalars contribute no change in value. A nontrivial value of an ambient element can still distinguish the powers of that element in an evaluated polynomial.

Related reading: [Adic Valuation Trivial On](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/adic-valuation-is-trivial-on.md).

## Statements

- [Triviality of a valuation on the base scalars](triviality-on-scalars.md)
- [Equivalent valuations are trivial on the same base](equivalence-preserves-triviality.md)
- [The value of a monomial with nonzero base coefficient](evaluating-a-monomial.md)
- [Above value one the degree determines a polynomial value](value-above-one.md)
- [A nonzero element of value different from one is transcendental over the base](transcendence-from-a-value.md)

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08 (19 July 2020), §7, Example 7.1(c), p. 106, and the function-field example on p. 113.
- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, version of 23 September 2026, §1, Proposition 1.17, pp. 11–12; Theorem 1.22, p. 15; Exercise 8, p. 18.
