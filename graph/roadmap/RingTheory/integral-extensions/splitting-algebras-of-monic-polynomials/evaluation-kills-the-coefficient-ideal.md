# Evaluation at a complete ordered factorization kills the coefficient ideal

Let $A$ be a commutative ring with identity and let $f\in A[T]$ be monic of degree $n\ge1$, written as

$$
f(T)=T^n+\sum_{j=1}^n(-1)^j a_j T^{n-j}.
$$

In $P=A[X_1,\ldots,X_n]$ let $e_j$ be the $j$th elementary symmetric polynomial and $I=(e_1-a_1,\ldots,e_n-a_n)$. For a commutative $A$-algebra $B$ with structure map $\phi:A\to B$, let $b=(b_1,\ldots,b_n)$ be a complete ordered factorization of $f$ over $B$. The evaluation map $\operatorname{ev}_b:P\to B$ sends coefficients by $\phi$ and each $X_i$ to $b_i$.

Then $I\subseteq\ker(\operatorname{ev}_b)$. In terms of the generators, $\operatorname{ev}_b(e_j)=\phi(a_j)$ for $1\le j\le n$.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [A complete ordered factorization over an algebra](complete-ordered-factorization.md)
- [The coefficient presentation of the splitting algebra](presentation.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Elementary symmetric polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md)
- [Evaluation on a variable](evaluation-on-a-variable.md)

## Proof depends on

- [Evaluation of an elementary symmetric polynomial](evaluation-of-elementary-symmetric-polynomials.md)
- [Viète’s formulas for a product of linear factors](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md)
- [Coefficients of a product of affine linear polynomials](../../../Algebra/polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)
- [Testing containment on generators](testing-containment-on-ideal-generators.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), *Journal of Algebra and Its Applications* **4** (2005), 59–75, numbering in arXiv:math/0211125v1, §1.1, (1.1.1), p. 3, and §1.3, (1.3.2)–(1.3.3) and the coefficient comparison immediately after them, p. 4.
