# Presenting a principal localization by adjoining one inverse

Let $R$ be a commutative ring with identity and $r\in R$. If $S$ is a localization of $R$ at the powers of $r$, there is a canonical $R$-algebra isomorphism $R[U]/(rU-1)\to S$. It sends the class of $U$ to the inverse of the image of $r$. This presentation does not require $r$ to be a non-zero-divisor.

## Idea

Imposing $rU=1$ forces $U$ to serve as the inverse. So a ring map out of $R$ that sends $r$ to a unit extends in exactly one way to the quotient. The isomorphism sends the class of a polynomial to its value at the inverse of $r$, with coefficients mapped to $S$.

Related reading: [Induced map on localizations away from an element](../exists-ring-hom-away-comp-eq.md), [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md).

## Statements

- [Presenting a principal localization by adjoining one inverse](one-variable-presentation.md)
- [Evaluating a quotient representative at the inverse](evaluation-at-the-inverse.md) — calculates the image of an individual polynomial representative.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Example 5.2 and Proposition 5.3, p. 19, for localization at the powers of one element and the one-variable presentation.
