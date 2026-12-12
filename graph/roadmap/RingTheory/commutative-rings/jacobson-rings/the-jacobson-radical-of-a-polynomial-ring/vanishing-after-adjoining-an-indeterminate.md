# Adjoining an indeterminate preserves a zero Jacobson radical

Let $R$ be a commutative ring with identity. If the Jacobson radical of $R$ is zero, then the Jacobson radical of the polynomial ring $R[X]$ is zero as well.

Indeed, each coefficient of a polynomial in $J(R[X])$ belongs to $J(R)$. When $J(R)=0$, that forces every coefficient to vanish. No Jacobson-ring hypothesis on $R$ is needed.

## Related results

- [Coefficients of polynomials in the Jacobson radical](coefficients-in-the-base-radical.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.jacobson_polynomial_eq_bot_of_jacobson_eq_bot](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Polynomial.lean#L43 "Ring.jacobson_polynomial_eq_bot_of_jacobson_eq_bot").
