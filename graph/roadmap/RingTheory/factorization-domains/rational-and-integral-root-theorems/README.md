# Rational and integral root theorems

What can the coefficients of a polynomial tell us about a root in the fraction field? Over a unique factorization domain they constrain the two parts of a reduced fraction separately. Clearing a denominator in a localization is the first step; bringing the resulting root back into the coefficient ring requires a different statement.

## Clearing a denominator

- [Clearing a root denominator in a localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L41 "scaleRoots_aeval_eq_zero_of_aeval_mk'_eq_zero")
- [The reduced numerator is a root of the scaled polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L49 "num_isRoot_scaleRoots_of_aeval_eq_zero")

## The two divisibility tests

- [The numerator of a root divides the constant coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L68 "num_dvd_of_is_root")
- [The denominator of a root divides the leading coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L88 "den_dvd_of_is_root")

## What monicity adds

- [A fraction-field root of a monic polynomial belongs to the base ring](monic-roots-in-the-base-ring.md)
- [A monic root is represented by a divisor of the constant coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L118 "exists_integer_of_is_root_of_monic")

## Related results

- [Rational root theorem](../factorization-in-polynomial-rings/rational-root-theorem.md): the two tests together for integer polynomials and rational roots.
- [Undergraduate ring theory: a reading guide](../../commutative-rings/undergraduate-ring-theory-reading-guide.md): section 8 gives an overview of the two divisibility tests.
- [Evaluating a scaled polynomial at a scaled argument](../../../Algebra/polynomials/univariate-polynomial-arithmetic/scaling-the-roots-of-a-polynomial/evaluation.md)
- [A primitive polynomial that divides over the field of fractions divides over the ring](../factorization-in-polynomial-rings/primitive-divisor-over-the-fraction-field.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 1.11, p. 11, proves the numerator and denominator tests for rational roots of integer polynomials. The arbitrary unique factorization domain is the scope of the pinned divisibility theorems.
- Thomas W. Judson, [*Abstract Algebra: Theory and Applications*](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml#L1578-L1592), chapter on polynomials, Exercise 18, for the integer-coefficient test as an exercise; [the earlier corollary](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/poly.xml#L830-L854) proves existence of an integer root dividing the nonzero constant term in the monic integer case. Neither passage asserts the general localization result.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, proof of Theorem (10.33), p. 65, for a fraction satisfying a monic equation over a unique factorization domain.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [clearing denominators and rational roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L34-L130), [the chosen reduced fraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/NumDen.lean#L34-L65), and [the coefficient rule for root scaling](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L34-L42).
