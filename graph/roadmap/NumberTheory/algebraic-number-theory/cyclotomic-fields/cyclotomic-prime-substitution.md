# Cyclotomic substitution at a prime exponent coprime to the index

Let $R$ be a commutative ring with identity, $n$ a natural number and $r$ a prime with $r\nmid n$. Write $\Phi_d$ for the image in $R[X]$ of the integer cyclotomic polynomial of index $d$. Then

$$
\Phi_n(X^r)=\Phi_{nr}(X)\Phi_n(X).
$$

The substitution replaces $X$ by $X^r$ and leaves the coefficients unchanged. The nondivisibility hypothesis excludes $n=0$ but allows $n=1$. There is no restriction on the characteristic of $R$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`Polynomial.cyclotomic_expand_eq_cyclotomic_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Expand.lean#L39 "Polynomial.cyclotomic_expand_eq_cyclotomic_mul") for the identity, [`Polynomial.expand_eq_comp_X_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Expand.lean#L47 "Polynomial.expand_eq_comp_X_pow") for the substitution and [`Polynomial.map_cyclotomic_int`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L238 "Polynomial.map_cyclotomic_int") for the coefficient convention.
