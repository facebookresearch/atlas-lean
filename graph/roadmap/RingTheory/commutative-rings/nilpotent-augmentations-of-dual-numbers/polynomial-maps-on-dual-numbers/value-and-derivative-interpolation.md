# Interpolating values and first derivatives over a finite field

Let $K$ be a finite field with $q$ elements. The value and derivative tables of a polynomial $h\in K[X]$ are the functions $a\mapsto h(a)$ and $a\mapsto h'(a)$ on $K$, where $h'$ is the formal derivative with respect to $X$.

For any two functions $U,V:K\to K$, there exists a polynomial $h\in K[X]$ of degree less than $2q$ such that

$$
h(a)=U(a)\quad\text{and}\quad h'(a)=V(a)\qquad\text{for every }a\in K.
$$

The degree bound allows the zero polynomial.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Degree from the largest exponent](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/degree-from-the-largest-exponent/statement.md)
- [Coefficients of the formal derivative](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)

## Proof depends on

- [Lagrange interpolation over a field](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md), for bounded-degree representatives of the tables.
- [Every element of a field with $q$ elements satisfies $a^q = a$](../../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md)
- [Lagrange's theorem](../../../../GroupTheory/group-basics/lagrange-theorem.md), for the additive order of $1$ in $K$.
- [Comparing repeated ordinary differentiation with a Hasse derivative](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md), at order one.
- [The product rule for Hasse differentiation](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md), at order one.
- [Natural degree of a product](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/natural-degree-of-a-product/statement.md), for the degree bound.

## Sources

- Hasan Al-Ezeh, Amr Ali Al-Maktry and Sophie Frisch, [*Polynomial functions on rings of dual numbers over residue class rings of the integers*](https://arxiv.org/abs/1910.00238v4), *Mathematica Slovaca* 71 (2021), no. 5, 1063–1088. In arXiv:1910.00238v4: §2, formal derivative before Lemma 2.7, p. 3; §4, Lemma 4.9, p. 10.
