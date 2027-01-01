# Extending the weight order to the homogenizing variable

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$ and $S=R[t]$. Fix positive integer weights $a=(a_1,\ldots,a_n)$ and write $w(x^u)=\sum_i a_i u_i$. Fix a monomial order $\tau$ on $R$. Let $\tau_a$ compare monomials first by weight (larger wins) and then by $\tau$. The order $\tau_{a'}$ on monomials of $S$, for $a'=(a_1,\ldots,a_n,1)$, compares $x^u t^i$ and $x^v t^j$ as follows:

1. The larger of $w(x^u)+i$ and $w(x^v)+j$ takes precedence.
2. At equal total weight, the monomial with **smaller** exponent of $t$ is larger.
3. If $i=j$ as well, compare $x^u$ and $x^v$ by $\tau$.

## Depends on

- [Monomial order](../monomial-order.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, the two orders defined at the bottom of p. 28 and the top of p. 29.
