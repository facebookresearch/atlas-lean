# Localizing the coefficients of a polynomial ring

Let $R$ be a commutative ring with identity, $M$ a multiplicative submonoid of $R$, and $S$ a commutative $R$-algebra realizing the localization $M^{-1}R$. For any set $I$, write $R[\mathbf X]$ and $S[\mathbf X]$ for the polynomial rings with variables $X_i$ indexed by $i\in I$. Let $C_R:R\to R[\mathbf X]$ send a coefficient to its constant polynomial. Applying $R\to S$ coefficientwise makes $S[\mathbf X]$ a localization of $R[\mathbf X]$ at the image submonoid $C_R(M)$. Equivalently, the induced map is an isomorphism of $R[\mathbf X]$-algebras

$$C_R(M)^{-1}R[\mathbf X]\;\xrightarrow{\ \sim\ }\; S[\mathbf X].$$

The specified denominators are constant polynomials. The index set need not be finite, and the map on coefficients need not be injective.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Example (8.23), p. 53, for extension of coefficients by tensor product in a polynomial algebra on finitely many variables. The localization statement with an arbitrary variable set is the pinned one.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.isLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Localization.lean#L40 "MvPolynomial.isLocalization").
