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

- [Projection onto a single weighted component](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/component-projection.md), for taking one component of a fixed total weight.
- The leading-monomial identity for a single homogenized polynomial directly before Proposition 3.10, p. 29.

## Expansion

Relate the leading monomial of $f^{\mathrm h}$ to that of $f$. For the opposite inclusion, reduce to a nonzero homogeneous element of $H_a(V)$ and track the least exponent of $t$ that survives cancellation.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, initial spaces on p. 24, the two orders on pp. 28–29 and Proposition 3.10(c) with its proof, p. 29.
