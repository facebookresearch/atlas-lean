# Choosing falling-factorial rows with nonzero determinant

Let $K$ be a field of characteristic zero and let $m,n\ge1$. Take pairwise distinct vectors $a_1,\ldots,a_n\in\mathbb N^m$. For $b,r\in\mathbb N$ put $(b)_r=\prod_{h=0}^{r-1}(b-h)$ in $K$, with the integers mapped to $K$ before subtraction and $(b)_0=1$.

There exist vectors $d^{(s)}\in\mathbb N^m$ for $0\le s<n$ with $\sum_{i=1}^m d_i^{(s)}\le s$ for each $s$ such that the matrix $B$ over $K$ given by

$$
B_{sj}=\prod_{i=1}^m(a_{j,i})_{d_i^{(s)}}\qquad(0\le s<n,\ 1\le j\le n)
$$

has nonzero determinant. In particular the first row consists of ones.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for the linear forms in independent indeterminates.
- [Evaluation of a regular function at a point](../../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/aeval.md), to distinguish their coefficient vectors.
- [Nonvanishing of a Vandermonde determinant over a domain](../../../../../LinearAlgebra/determinants-and-matrix-identities/nonvanishing-of-a-vandermonde-determinant.md), applied to the linear forms as elements of the polynomial domain, with the matrix transposed.
- Invariance of the determinant under transposition, multilinearity in the rows and the change from powers to falling factorials without increasing the total degree in a row (proof of Theorem 3, p. 5).

## Expansion

Show the generic linear forms are distinct using characteristic zero. Expand their powers in each row in products of falling factorials in the exponent coordinates. Keep the total order at most $s$ in row $s$ when changing bases. Use multilinearity to deduce existence of a nonzero determinant over $K$ from the nonzero polynomial determinant.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://arxiv.org/pdf/1301.6598v1), arXiv:1301.6598v1 (24 January 2013), falling factorials and the Vandermonde formula, pp. 2–3; row bounds in (3), p. 4; proof of Theorem 3, p. 5, the determinant in (4) and the contradiction using the Vandermonde determinant of linear forms.
- The [arXiv record](https://arxiv.org/abs/1301.6598) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*The American Mathematical Monthly* **117** (2010), no. 8, 722–727](https://doi.org/10.4169/000298910X515785) (not read; unverified).
