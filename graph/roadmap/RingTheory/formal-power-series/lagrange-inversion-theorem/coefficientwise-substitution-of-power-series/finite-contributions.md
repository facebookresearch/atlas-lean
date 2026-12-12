# Only finitely many source monomials contribute to a given coefficient

Let $R$ and $S$ be commutative rings with identity, with $S$ an $R$-algebra via $\phi:R\to S$. Let $f$ be a formal series over $R$ in variables $(X_i)_{i\in I}$. Choose a series $a_i$ over $S$ in variables $(Y_j)_{j\in J}$ for each $i$. Assume that each $a_i$ has nilpotent constant coefficient and that, for each target monomial, only finitely many $a_i$ have a nonzero coefficient there.

For a finitely supported exponent vector $d:I\to\mathbb N$, put $a^d=\prod_{i:\,d(i)\ne0}a_i^{d(i)}$, with empty product $1$. Fix any finitely supported target exponent $e:J\to\mathbb N$. Then only finitely many $d$ satisfy

$$\phi\bigl([X^d]f\bigr)\,[Y^e]a^d\ne0\quad\text{in }S.$$

This is finiteness of the nonzero contributions to **one** target coefficient. It does not require that $f$ be a polynomial, nor does it assert that a single finite set of source monomials suffices for every $e$.

## Related results

- [Admissible families of formal power series](admissible-families.md)
- [The coefficient of a multivariate formal substitution](coefficient-formula.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_subst_finite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Substitution.lean#L330 "MvPowerSeries.coeff_subst_finite").
