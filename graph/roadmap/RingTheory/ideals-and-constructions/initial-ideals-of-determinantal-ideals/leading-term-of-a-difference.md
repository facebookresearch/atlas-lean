# Leading term after subtracting a polynomial of smaller leading exponent

Let $R$ be a commutative ring with identity and fix a monomial order on $R[X_s:s\in\sigma]$ for any variable set $\sigma$. Write $d(f)$ for the greatest exponent in the support of $f$ in this order, with $d(0)=0$, and $\operatorname{LT}(f)$ for the corresponding term including its coefficient, with $\operatorname{LT}(0)=0$. If $f,g$ are polynomials with $d(g)\prec d(f)$, then

$$
\operatorname{LT}(f-g)=\operatorname{LT}(f).
$$

## Sources

- Mathlib, [`MonomialOrder.leadingTerm_sub_of_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L1220-L1221), `Mathlib.RingTheory.MvPolynomial.MonomialOrder`, revision `fc4f59e577fe`.
