# Localizing the coefficients of a polynomial ring

Let $R$ be a commutative ring with identity, $M$ a multiplicative submonoid of $R$, and $S$ a commutative $R$-algebra realizing the localization $M^{-1}R$. For any set $I$ of variables, applying $R\to S$ coefficientwise makes the polynomial ring $S[\mathbf X]$ a localization of $R[\mathbf X]$ at the submonoid of constant polynomials $C_R(M)$. The index set need not be finite, and the map $R\to S$ need not be injective.

## Idea

Inverting the elements of $M$ inside the coefficients of a polynomial ring is the same as inverting the corresponding constant polynomials in the whole polynomial ring. The variables stay free: only constants become units, so the result is not a ring of rational functions. A fraction $a/m$ of $S$, seen as a constant polynomial, is then the fraction of the two constant polynomials attached to $a$ and $m$. For the general localization statement, see [Coefficient localization of a multivariate polynomial ring](../../coefficient-localization-of-a-multivariate-polyn/coefficient-localization-of-a-multivariate-polyn.md).

## Statements

- [Localizing the coefficients of a polynomial ring](inverting-coefficients.md)
- [A coefficient fraction as a constant polynomial](fractions-as-constant-polynomials.md) — the image of a coefficient fraction under the identification of the main statement.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (8.23), p. 53, for finite-variable polynomial base change.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 5.1, p. 19, formula (8), for the image of a fraction under an induced ring map.
