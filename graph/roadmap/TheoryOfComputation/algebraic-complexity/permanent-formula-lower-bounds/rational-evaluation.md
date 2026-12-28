# Rational evaluation and validity of a formula

Let $F$ be a field and $X$ a finite set of indeterminates. Evaluate an arithmetic formula $T$ in the rational function field $F(X)=\operatorname{Frac}(F[X])$. The value $R(T)$ is defined only for **valid** trees. Define validity and value together, starting at the leaves:

- Every leaf is valid. Its value is the image in $F(X)$ of its variable or constant polynomial.
- A sum, difference or product is valid exactly when both children are valid. Apply the indicated field operation to their values in left-to-right order.
- A quotient $U/V$ is valid exactly when both children are valid and $R(V)\ne 0$ in $F(X)$. Its value then is $R(U)/R(V)$.

The test is for the zero rational function, not for a zero at some assignment of the variables.

## Depends on

- [Arithmetic formula trees](arithmetic-formula-trees.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Field of fractions](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md)
- [Embedding in the field of fractions](../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/embedding-in-the-fraction-field.md)

## Sources

- R. Andrews and A. Wigderson, [*Constant-Depth Arithmetic Circuits for Linear Algebra Problems*](https://arxiv.org/pdf/2404.10839v2), FOCS 2024, arXiv:2404.10839v2, §2.2.1, Definition 2.1 and the following paragraph, for formal rational evaluation and the restriction at each division.
- P. Hrubeš and I. Tzameret, [*Short Proofs for the Determinant Identities*](https://arxiv.org/pdf/1112.6265v2), SIAM Journal on Computing (2015), arXiv:1112.6265v2, §2.3, first paragraph, for the nonzero test and its distinction from pointwise nonvanishing. Their division gate takes a reciprocal.
- L. Alcock et al., [*Arithmetic Expression Construction*](https://erikdemaine.org/papers/ArithmeticGames_ISAAC2020/paper.pdf), ISAAC 2020, authors' copy, §1.2, lines 95–98, and §2.1, lines 192–198, for subtree evaluation and the four binary operations.
