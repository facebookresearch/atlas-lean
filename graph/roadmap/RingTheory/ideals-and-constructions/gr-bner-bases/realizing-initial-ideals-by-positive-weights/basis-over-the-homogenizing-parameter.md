# A basis over the homogenizing parameter

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$ and $S=R[t]$. Fix positive integer weights $a=(a_1,\ldots,a_n)$ and write $w(x^u)=\sum_i a_i u_i$. For a $K$-linear subspace $V\subseteq R$, write $H_a(V)$ for the $K[t]$-submodule of $S$ spanned by the weight homogenizations $f^{\mathrm h}$ of all nonzero $f\in V$. Fix a monomial order $\tau$ on $R$. Let $\tau_a$ compare monomials first by weight (larger wins) and then by $\tau$. Let $B$ be the set of monomials of $R$ which are not the $\tau_a$-largest monomial of any nonzero element of $V$. The residue classes of $B$ form a $K[t]$-basis of the quotient module $S/H_a(V)$.

This need not be a ring quotient. For $V=0$ the indexing set is all monomials of $R$; for $V=R$ the basis is empty.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Submodule](../../../../Algebra/modules/submodule.md), for the subspace $V$.
- [Weight homogenization of a polynomial subspace](weight-homogenization-of-a-subspace.md)
- [Monomial order](../monomial-order.md)
- [Extending the weight order to the homogenizing variable](monomial-order-with-the-homogenizing-variable.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md), for the order $\tau_a$.
- [Projection onto a single weighted component](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/component-projection.md), for the terms of one weight.

## Informally uses

- [The initial space of a homogenized subspace](initial-space-of-a-homogenized-subspace.md)

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, the two orders on pp. 28–29 and Proposition 3.10(d), including the explicit basis in its proof, p. 29; see also Proposition 3.4(g), p. 25.
