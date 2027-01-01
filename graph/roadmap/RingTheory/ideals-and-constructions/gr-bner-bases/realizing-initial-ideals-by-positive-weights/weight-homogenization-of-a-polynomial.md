# Weight homogenization of a polynomial

Let $K$ be a field, $R=K[x_1,\ldots,x_n]$ and $S=R[t]$. Fix positive integer weights $a=(a_1,\ldots,a_n)$ and write $w(x^u)=\sum_i a_i u_i$. Write a nonzero polynomial $f$ as $\sum_{u\in F}c_u x^u$ with $F\subseteq\mathbb N^n$ its finite support, and set $d=\max_{u\in F}w(x^u)$. Its **weight homogenization** is the element of $S$ given by

$$
f^{\mathrm h}=\sum_{u\in F}c_u x^u t^{d-w(x^u)}.
$$

The extra variable $t$ has weight one. The definition here takes only nonzero inputs, so it uses no maximum of an empty support.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals: An introduction*](https://www.home.uni-osnabrueck.de/wbruns/brunsw/pdf-article/BrunsConca_2003.pdf), in *Commutative Algebra, Singularities and Computer Algebra* (Kluwer, 2003), 9–66, §3, the grading on p. 24 and the definition before (2) on p. 27.
