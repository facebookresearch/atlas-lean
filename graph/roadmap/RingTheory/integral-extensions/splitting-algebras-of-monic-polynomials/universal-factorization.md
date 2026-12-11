# The universal roots give a complete factorization

Let $A$ be a commutative ring with identity and $f\in A[T]$ a monic polynomial of degree $n\geq1$. Write $S$ for its splitting algebra and $\tau_1,\ldots,\tau_n$ for the ordered universal roots. Let $f_S$ denote the polynomial obtained by applying the structure map $A\to S$ to its coefficients. Then

$$f_S(T)=\prod_{i=1}^n(T-\tau_i)\qquad\text{in }S[T].$$

The equality is between polynomials over the splitting algebra, not merely a list of equations obtained by evaluating $f$ at individual elements.

## Depends on

- [The coefficient presentation of the splitting algebra](presentation.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Coefficients of a product of affine linear polynomials](../../../Algebra/polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)

## Proof depends on

- [The coefficient presentation of the splitting algebra](presentation.md)
- [Coefficients of a product of affine linear polynomials](../../../Algebra/polynomials/coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/quotient-ring.md)

## Expansion

Use the elementary symmetric coefficient identity in the polynomial ring and pass it through the quotient map.

## Related results

- [Viète’s formulas for a product of linear factors](https://github.com/facebookresearch/atlas-lean/blob/31dd9b38c2029fb9976be554446236d521f6ce95/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/vieta.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.1, identity (1.1.1), and §1.2, identity (1.2.1), p. 3.
