# Polynomial models for localization

There are two roles a polynomial variable can play when forming fractions. If the denominators come from the coefficient ring, the variables remain indeterminates: localizing before or after adjoining them gives the same polynomial algebra. If the goal is to invert one coefficient $r$, a new variable can instead stand for its inverse. The relation $rU=1$ makes its role explicit.

## When the denominators are coefficients

- [Localizing the coefficients of a polynomial ring](inverting-coefficients.md)
- [A coefficient fraction as a constant polynomial](fractions-as-constant-polynomials.md)

## When a variable represents an inverse

- [Presenting a principal localization by adjoining one inverse](one-variable-presentation.md)
- [Evaluating a quotient representative at the inverse](evaluation-at-the-inverse.md)

## Related results

- [Induced map on localizations away from an element](../exists-ring-hom-away-comp-eq.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The degree-zero ring away from a product as a principal localization](https://github.com/facebookresearch/atlas-lean/blob/66fa696fa03f463884e6e7a6e664fb0be04ababd/graph/roadmap/RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/homogeneous-localization/localizing-a-second-time.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (8.23), p. 53, for finite-variable polynomial base change.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 5.1 and its proof, pp. 18–19, and Example 5.2 and Proposition 5.3, p. 19, for ring maps out of localizations and the one-variable presentation.
