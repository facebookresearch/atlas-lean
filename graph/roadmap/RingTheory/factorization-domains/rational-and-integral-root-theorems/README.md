# Rational and integral root theorems

What can the coefficients of a polynomial tell us about a root in the fraction field? Over a unique factorization domain they constrain the two parts of a reduced fraction separately. Clearing a denominator in a localization is the first step; bringing the resulting root back into the coefficient ring requires a different statement.

## Clearing a denominator

- [Clearing a root denominator in a localization](clearing-a-denominator-in-a-localization.md)
- [The reduced numerator is a root of the scaled polynomial](the-numerator-as-a-scaled-root.md)

## The two divisibility tests

- [The numerator of a root divides the constant coefficient](the-numerator-and-the-constant-coefficient.md)
- [The denominator of a root divides the leading coefficient](the-denominator-and-the-leading-coefficient.md)

## What monicity adds

- [A fraction-field root of a monic polynomial belongs to the base ring](monic-roots-in-the-base-ring.md)
- [A monic root is represented by a divisor of the constant coefficient](a-base-ring-divisor-representing-the-root.md)

## Related results

- [Rational root theorem](https://github.com/facebookresearch/atlas-lean/blob/538731db6bf8b2036d7a0d04495bd46a65577e66/graph/roadmap/RingTheory/factorization-domains/factorization-in-polynomial-rings/rational-root-theorem.md): the two tests together for integer polynomials and rational roots.
- [Undergraduate ring theory: a reading guide](../../commutative-rings/undergraduate-ring-theory-reading-guide.md): section 8 gives an overview of the two divisibility tests.
- [Evaluating a scaled polynomial at a scaled argument](https://github.com/facebookresearch/atlas-lean/blob/42d3a83a03ea5ab76f2c75c201d9e9361fb96505/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/evaluation.md)
- [A scalar clears an element exactly when its denominator divides the scalar](https://github.com/facebookresearch/atlas-lean/blob/2d0978bae9e4dd75c4038f9fe575d0864a569a02/graph/roadmap/RingTheory/integral-extensions/denominators-of-algebraic-elements/divisibility-test.md)
- [A primitive polynomial that divides over the field of fractions divides over the ring](https://github.com/facebookresearch/atlas-lean/blob/538731db6bf8b2036d7a0d04495bd46a65577e66/graph/roadmap/RingTheory/factorization-domains/factorization-in-polynomial-rings/primitive-divisor-over-the-fraction-field.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 1.11, p. 11, proves the numerator and denominator tests for rational roots of integer polynomials. The arbitrary unique factorization domain is the scope of the pinned divisibility theorems.
- Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml#L1578-L1592), chapter on polynomials, Exercise 18, for the integer-coefficient test as an exercise; [the earlier corollary](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml#L830-L854) proves existence of an integer root dividing the nonzero constant term in the monic integer case. Neither passage asserts the general localization result.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (10.33), p. 65, for a fraction satisfying a monic equation over a unique factorization domain.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [clearing denominators and rational roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L34-L130), [the chosen reduced fraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/NumDen.lean#L34-L65), and [the coefficient rule for root scaling](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L34-L42).
