# Standard smooth algebra

Let $R$ be a commutative ring with identity. A *standard smooth presentation* over $R$ consists of integers $0\le c\le n$ and polynomials $f_1,\ldots,f_c\in R[x_1,\ldots,x_n]$ such that the determinant

$$
\det\Big(\frac{\partial f_j}{\partial x_i}\Big)_{1\le i,j\le c}
$$

maps to a unit in $A=R[x_1,\ldots,x_n]/(f_1,\ldots,f_c)$. A commutative $R$-algebra $S$ is *standard smooth* over $R$ if it is isomorphic as an $R$-algebra to such a quotient $A$. For $c=0$ there are no equations, the empty determinant is $1$, and $A$ is the polynomial algebra in $n$ variables. The Jacobian block is formed by the first $c$ variables; any $c$ of the variables can be moved to the first places by renaming.

The partial derivatives are formal: $\partial/\partial x_i$ is the $R$-linear map that sends a monomial $x_1^{a_1}\cdots x_n^{a_n}$ to $a_i\,x_1^{a_1}\cdots x_i^{a_i-1}\cdots x_n^{a_n}$, and to $0$ if $a_i=0$. The determinant of a $c\times c$ matrix $(m_{jk})$ over a commutative ring is $\sum_{\sigma}\operatorname{sgn}(\sigma)\prod_{j=1}^cm_{j\sigma(j)}$, with one term for each permutation $\sigma$ of $\{1,\ldots,c\}$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Proof depends on

This page gives a definition; there is no proof.

## Expansion

First compare the definition with the cited one, in particular the order of the variables in the Jacobian block and the case $c=0$.

## Related topics

- [Kähler differentials of a standard smooth algebra](differentials-of-a-standard-smooth-algebra.md)
- [A differential criterion for standard smoothness of a finitely presented algebra](../../smooth-and-formally-smooth-algebras/a-differential-criterion-for-standard-smoothness/a-differential-criterion-for-standard-smoothness.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.137 (Smooth ring maps), Definition 10.137.5, <https://stacks.math.columbia.edu/tag/00T1>; the definition has the tag 00T6, <https://stacks.math.columbia.edu/tag/00T6>.
