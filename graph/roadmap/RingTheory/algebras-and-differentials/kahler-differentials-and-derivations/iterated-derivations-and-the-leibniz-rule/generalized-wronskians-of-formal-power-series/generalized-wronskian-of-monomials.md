# The generalized Wronskian of monomials as a determinant of falling factorials

Let $K$ be a field, let $m,n\ge1$, let $d_1,\ldots,d_n\in\mathbb N^m$ and $c_1,\ldots,c_n\in K$, and put $M_j=c_j\prod_{i=1}^mx_i^{d_{ji}}$. Choose $\alpha^{(0)},\ldots,\alpha^{(n-1)}\in\mathbb N^m$ with $\sum_i\alpha^{(s)}_i\le s$, and let $\Delta_s=\prod_{i=1}^m\partial_{x_i}^{\alpha^{(s)}_i}$ be the mixed formal partial derivatives. Let

$$
D=\det\Bigl(\ \prod_{i=1}^m\ \prod_{r=0}^{\alpha^{(s)}_i-1}(d_{ji}-r)\Bigr)_{0\le s<n,\;1\le j\le n}\in\mathbb Z,\qquad
\sigma=\sum_{j=1}^nd_j-\sum_{s=0}^{n-1}\alpha^{(s)}\in\mathbb Z^m .
$$

1. If $\sigma\in\mathbb N^m$, then the [generalized Wronskian](determinant-of-iterated-partials.md) of $M_1,\ldots,M_n$ is

    $$
    \det\bigl(\Delta_s(M_j)\bigr)_{0\le s<n,\;1\le j\le n}=c_1c_2\cdots c_n\,D\,\prod_{i=1}^mx_i^{\sigma_i}\quad\text{in }K[[x_1,\ldots,x_m]].
    $$

2. If $\sigma$ has a negative coordinate, then $D=0$ and the generalized Wronskian is $0$.

In particular the generalized Wronskian is not $0$ if all $c_j$ are different from $0$ and the image of $D$ in $K$ is not $0$. The exponents $d_j$ need not be distinct, and entries with $\alpha^{(s)}_i>d_{ji}$ for some $i$ are $0$ on both sides.

## Depends on

- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md)

## Proof depends on

- [Formal differentiation in one chosen variable](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/first-partial-as-a-derivation.md), for the derivative of a monomial
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof

In row $s$ and column $j$, differentiation gives zero if some $\alpha^{(s)}_i$ exceeds $d_{ji}$; the corresponding product of falling factorials is also zero. Otherwise the entry is $c_j\prod_{i=1}^m\prod_{r=0}^{\alpha^{(s)}_i-1}(d_{ji}-r)$ times the monomial with exponent $d_j-\alpha^{(s)}$. A nonzero permutation term of $D$ uses each row and column once, so $\sigma$ is the exponent of the same term of the generalized Wronskian. The signed coefficients of these terms sum to $c_1c_2\cdots c_n\,D$ in $K$. If every permutation term of $D$ is zero, both determinants vanish; if one is not zero, $\sigma$ has nonnegative coordinates and the coefficient sum gives the formula.

## Expansion

Source check: compare the formula with the monomial case of the proof of Theorem 3 in the article cited below.

## Related results

- [Wronskian of a family of monomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/wronskian-of-a-family-of-monomials.md), for one variable and the rows $\alpha^{(s)}=s$

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727; in [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), monomial case of the proof of Theorem 3, pp. 4–5: background, for generalized Wronskians of monomials; p. 5, the monomial factorization in and around equation (4), for the formula with nonzero coefficients and pairwise distinct exponents in characteristic zero; p. 2, proof of Lemma 1, for the ordinary derivative and falling-factorial convention.
- The formula in this form and its proof are derived here.
