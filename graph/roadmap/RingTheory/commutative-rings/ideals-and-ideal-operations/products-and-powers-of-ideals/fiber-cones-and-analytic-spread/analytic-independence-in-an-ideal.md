# Analytic independence in an ideal

Let $(R,\mathfrak m)$ be a Noetherian local ring with residue field $k=R/\mathfrak m$. Fix an ideal $I$ of $R$ and a tuple $a_1,\ldots,a_s$ in $I$. The tuple is **analytically independent in $I$** if, for every integer $d\ge 0$ and every homogeneous polynomial $P\in R[T_1,\ldots,T_s]$ of total degree $d$,

$$
P(a_1,\ldots,a_s)\in\mathfrak m I^d
\quad\Longrightarrow\quad
\text{every coefficient of }P\text{ belongs to }\mathfrak m.
$$

Equivalently, the degree-one classes $a_i+\mathfrak m I$ in the fiber cone $F(I)$ are algebraically independent over $k$: the evaluation map

$$
k[T_1,\ldots,T_s]\longrightarrow F(I),\qquad T_i\longmapsto a_i+\mathfrak m I
$$

is injective. The tuple need not generate $I$. For $s=0$ the polynomial ring on the left is $k$.

## Depends on

- [The fiber cone of an ideal](fiber-cone.md)
- [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Homogeneity for a choice of variable weights](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/weighted-homogeneity.md), with every variable of weight one.

## Proof depends on

- [Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)
- [Coefficients of a weighted component](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/coefficient-test.md)
- [Reconstructing a polynomial from its weighted components](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/weighted-homogeneous-components/reconstruction.md)

## Expansion

The comparison of the two formulations needs the compatibility of homogeneous evaluation with reduction of coefficients modulo $\mathfrak m$ in each degree of $F(I)$.

## Sources

- I. Swanson and C. Huneke, [*Integral Closure of Ideals, Rings, and Modules*](https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf), LMS Lecture Note Series 336, author PDF of 5 July 2024, §8.9, Exercise 8.26, p. 182 (coefficient condition), and §5.1, Definition 5.1.5, p. 100 (fiber cone). The equivalent injectivity criterion is derived here.
