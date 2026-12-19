# S-polynomial without division by leading coefficients

Let $R$ be a commutative ring with identity and fix a monomial order on $R[X_s:s\in\sigma]$ for any variable set $\sigma$. For a nonzero polynomial $f$ write $d(f)$ for its leading exponent and $c(f)$ for its leading coefficient. Set $d(0)=0$ and $c(0)=0$. For polynomials $f,g$ the **S-polynomial** is

$$
S(f,g)=c(g)X^{d(g)-d(f)} f-c(f)X^{d(f)-d(g)} g,
$$

where subtraction of exponents is coordinatewise with negative differences replaced by zero.

## Sources

- Mathlib, [`MonomialOrder.sPolynomial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/MonomialOrder.lean#L1167-L1169), `Mathlib.RingTheory.MvPolynomial.MonomialOrder`, revision `fc4f59e577fe`.
