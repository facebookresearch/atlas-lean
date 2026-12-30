# A coefficient fraction as a constant polynomial

Let $R$ be a commutative ring with identity, $M$ a multiplicative submonoid of $R$, and $S$ a commutative $R$-algebra realizing the localization $M^{-1}R$. For any set $I$, write $R[\mathbf X]$ and $S[\mathbf X]$ for the polynomial rings with variables $X_i$ indexed by $i\in I$. Write $C_R$ and $C_S$ for the constant-polynomial maps and identify $S[\mathbf X]$ with the localization at $C_R(M)$ by the coefficientwise map. For $a\in R$ and $m\in M$,

$$C_S\!\left(\frac{a}{m}\right)=\frac{C_R(a)}{C_R(m)}\quad\text{in }S[\mathbf X].$$

On the left the fraction is formed in $S$ before taking a constant polynomial. On the right it is formed in the localized polynomial ring; its denominator is the constant polynomial attached to the same $m$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), proof of Proposition 5.1, p. 19, formula (8), for the image of a fraction under an induced ring map. The constant-polynomial identity is the pinned specialization.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MvPolynomial.isLocalization_C_mk'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Localization.lean#L44 "MvPolynomial.isLocalization_C_mk'").
