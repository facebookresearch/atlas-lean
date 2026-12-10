# The polynomial ring over a unique factorization domain is a unique factorization domain

Let $A$ be a unique factorization domain: an integral domain in which every nonzero element that is not a unit is a product of finitely many irreducible elements, in exactly one way up to the order of the factors and multiplication of the factors by units. Then the polynomial ring $A[X]$ is a unique factorization domain.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Irreducible elements of the polynomial ring over a unique factorization domain](irreducible-elements-of-the-polynomial-ring.md)
- [The content of a product is the product of the contents](content-is-multiplicative.md)
- [Every polynomial over the field of fractions is a constant times a primitive polynomial](content-decomposition.md)
- [A primitive polynomial that divides over the field of fractions divides over the ring](primitive-divisor-over-the-fraction-field.md)

## Remarks

- Mathlib proves that the polynomial ring over a commutative ring that is a unique factorization monoid, in Mathlib's sense, is again a unique factorization monoid ([Polynomial.uniqueFactorizationMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/UniqueFactorization.lean#L90 "Polynomial.uniqueFactorizationMonoid")).

## Sources

- J. S. Milne, *A Primer of Commutative Algebra*, version 4.03, 23 March 2020, https://www.jmilne.org/math/xnotes/CA.pdf, Section 4 (Unique factorization), Theorem 4.9, p. 17; the definition of a unique factorization domain is on p. 15.
- The Stacks Project Authors, *The Stacks Project*, Section 10.120 (Factorization, Tag 034O), Lemma 10.120.10, Tag 0BC1, https://stacks.math.columbia.edu/tag/0BC1, first sentence; read 10 December 2026, when the tag's history recorded the statement as created on 27 May 2015 and the proof as last changed on 15 December 2015 (commit 6c3592d).
