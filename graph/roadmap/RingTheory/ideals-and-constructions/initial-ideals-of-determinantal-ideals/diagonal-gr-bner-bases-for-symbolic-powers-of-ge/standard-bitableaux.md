# Minors, shapes and standard bitableaux

For positive integers $m,n$ and a field $K$, let $X=(X_{ij})$ be an $m\times n$ matrix of independent variables and $R=K[X]$ the polynomial ring in its entries. For lists $a,b$ of length $t$ of row and column indices, write

$$
[a\mid b]=\det(X_{a_i b_j})_{1\le i,j\le t}\in K[X].
$$

A minor has both lists strictly increasing. Its size is $t$; the empty lists give the empty minor of value $1$. For minors $[a\mid b]$ and $[c\mid d]$ of sizes $t,u$, respectively, put

$$
[a\mid b]\preceq[c\mid d]\quad\Longleftrightarrow\quad
t\ge u\ \text{ and }\ a_i\le c_i,\ b_i\le d_i\quad(1\le i\le u).
$$

The strict order $\prec$ excludes equality of labels. A **bitableau** is a list of minors with weakly decreasing sizes, representing their product in $K[X]$. Its shape is the list of sizes. Trailing empty minors are padding by zeros in the shape, not new bitableaux. A **standard bitableau** is a chain in the displayed order, from least to greatest, allowing repetitions. The empty list is standard and represents $1$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

None.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, pp. 3–4, including the convention on padding, the distinction between labels and products, and the order before Theorem 1.1.
- Book chapter: [*Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66](https://doi.org/10.1007/978-94-007-1092-4_2) (not read; unverified).
