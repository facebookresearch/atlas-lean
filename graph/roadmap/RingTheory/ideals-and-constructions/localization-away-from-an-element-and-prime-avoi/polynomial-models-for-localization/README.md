# Polynomial models for localization

Let $R$ be a commutative ring with identity and $r\in R$. If $S$ is a localization of $R$ at the powers of $r$, there is a canonical $R$-algebra isomorphism $R[U]/(rU-1)\to S$. It sends the class of $U$ to the inverse of the image of $r$. This presentation does not require $r$ to be a non-zero-divisor.

## Idea

Imposing $rU=1$ forces $U$ to serve as the inverse. A homomorphism out of the quotient is therefore fixed by its values on $R$ once it sends $r$ to a unit. By contrast, when one localizes the coefficients of a polynomial algebra, its polynomial variables remain free.

Related reading: [Induced map on localizations away from an element](../exists-ring-hom-away-comp-eq.md), [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md).

## Statements

- [Presenting a principal localization by adjoining one inverse](one-variable-presentation.md)
- [Evaluating a quotient representative at the inverse](evaluation-at-the-inverse.md) — calculates the image of an individual polynomial representative.
- [Localizing the coefficients of a polynomial ring](inverting-coefficients.md) — compares polynomial algebras when only coefficients are inverted.
- [A coefficient fraction as a constant polynomial](fractions-as-constant-polynomials.md) — identifies how a coefficient fraction enters the polynomial localization.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (8.23), p. 53, for finite-variable polynomial base change.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 5.1 and its proof, pp. 18–19, and Example 5.2 and Proposition 5.3, p. 19, for ring maps out of localizations and the one-variable presentation.
