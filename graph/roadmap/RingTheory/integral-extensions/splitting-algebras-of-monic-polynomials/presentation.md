# The coefficient presentation of the splitting algebra

Let $A$ be a commutative ring with identity and write a monic polynomial of degree $n\geq1$ as

$$f(T)=T^n+\sum_{j=1}^{n}(-1)^j a_j T^{n-j}.$$

For $1\leq j\leq n$, let $e_j$ be the $j$th elementary symmetric polynomial in independent variables $X_1,\ldots,X_n$. The **splitting algebra** of $f$ over $A$ is the $A$-algebra

$$S=A[X_1,\ldots,X_n]/(e_1-a_1,\ldots,e_n-a_n).$$

The structure map sends each coefficient to its class. Write $\tau_i$ for the class of $X_i$. These are the universal roots with the displayed indexing.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Form the quotient by the coefficient comparisons for a complete product of monic linear factors. The indexing of the coefficients includes the alternating signs.

## Related results

- [Elementary symmetric polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/elementary-polynomials.md)

## Sources

- T. Ekedahl and D. Laksov, [*Splitting algebras, symmetric functions and Galois theory*](https://arxiv.org/pdf/math/0211125v1), J. Algebra Appl. 4 (2005), 59–75; arXiv:math/0211125v1, §1.1 and Definition 1.2, p. 3, for the coefficient convention and the presentation.
