# The initial space of a homogenized subspace

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$ and $S=R[t]$. Fix positive integer weights $a=(a_1,\ldots,a_n)$ and write $w(x^u)=\sum_i a_i u_i$. For a $K$-linear subspace $V\subseteq R$, write $H_a(V)$ for the $K[t]$-submodule of $S$ spanned by the weight homogenizations $f^{\mathrm h}$ of all nonzero $f\in V$. Fix a monomial order $\tau$ on $R$. Let $\tau_a$ compare monomials first by weight (larger wins) and then by $\tau$. On $S$ use $\tau_{a'}$, comparing total weight with $t$ of weight one, then favoring the smaller exponent of $t$, then using $\tau$. Write $\operatorname{in}_\rho(W)$ for the $K$-span of the largest monomials of the nonzero elements of a polynomial subspace $W$ under the order $\rho$. Then

$$
\operatorname{in}_{\tau_{a'}}(H_a(V))
=\operatorname{span}_{K[t]}\bigl(\operatorname{in}_{\tau_a}(V)\bigr)\subseteq S.
$$

Here $R$ is embedded in $S$ as the polynomials constant in $t$. The initial space of the zero subspace is zero.

## Depends on

- [Weight homogenization of a polynomial subspace](weight-homogenization-of-a-subspace.md)
- [Extending the weight order to the homogenizing variable](monomial-order-with-the-homogenizing-variable.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Weight homogenization of a polynomial](weight-homogenization-of-a-polynomial.md): $f^{\mathrm h}=\sum_u c_ux^ut^{d-w(x^u)}$, homogeneous of total weight $d$, the largest weight in the support of $f$.
- [Extending the weight order to the homogenizing variable](monomial-order-with-the-homogenizing-variable.md): the order $\tau_{a'}$: total weight first, then the smaller exponent of $t$, then $\tau$.
- [Projection onto a single weighted component](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/component-projection.md): the projection onto the terms of one total weight, for $t$ of weight one.
- [Specializing a weight homogenization at a scalar](specialization-of-a-weight-homogenization.md): at $t=1$, $f^{\mathrm h}$ specializes to $f$.
- Evaluation at $t=1$ is a ring homomorphism $S\to R$ fixing $R$ (Mathlib, `Polynomial.evalRingHom`).
- Evaluating a monomial: $(c\,t^j)|_{t=\lambda}=c\lambda^j$ (Mathlib, `Polynomial.eval_monomial`).
- Multiplying by $t^j$ shifts coefficients by $j$ (Mathlib, `Polynomial.coeff_mul_X_pow'`).
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): a coefficient in $K[t]$ is a finite sum $\sum_j\lambda_jt^j$, so $K[t]$-combinations of the $f^{\mathrm h}$ are $K$-combinations of the $t^jf^{\mathrm h}$.
- The $K[t]$-span of a set is the $K[t]$-span of its $K$-span (Mathlib, `Submodule.span_span_of_tower`), and an element of a span is a finite linear combination of spanning elements (Mathlib, `Submodule.mem_span_iff_exists_finset_subset`).
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md): a polynomial is a finite sum of monomials with uniquely determined coefficients, so the terms of $g_e$ and of $f$ correspond.

## Expansion

- Check the two orders and Proposition 3.10(c) against W. Bruns and A. Conca, *Gröbner bases and determinantal ideals: An introduction* (2003), §3, pp. 28–29.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, initial spaces on p. 24, the two orders on pp. 28–29 and Proposition 3.10(c) with its proof, p. 29.
