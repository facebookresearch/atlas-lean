# Leading term of a product without zero divisors

Let $R$ be a commutative semiring with identity and no zero divisors. Fix a monomial order on $R[X_s:s\in\sigma]$ for any variable set $\sigma$. Let $\operatorname{LT}$ denote the leading term including its coefficient, with $\operatorname{LT}(0)=0$. For any two polynomials $f,g$, including zero factors,

$$
\operatorname{LT}(fg)=\operatorname{LT}(f)\operatorname{LT}(g).
$$

## Sources

- Mathlib, [`MonomialOrder.leadingTerm_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L903-L904), `Mathlib.RingTheory.MvPolynomial.MonomialOrder`, revision `fc4f59e577fe`.
