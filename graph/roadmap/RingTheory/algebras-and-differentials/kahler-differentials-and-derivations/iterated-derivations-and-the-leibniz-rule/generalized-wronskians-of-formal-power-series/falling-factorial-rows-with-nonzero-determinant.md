# Falling-factorial rows of bounded degree with nonzero determinant

Let $K$ be a field, let $m,n\ge1$, and let $d_1,\ldots,d_n\in K^m$ be pairwise distinct, with coordinates $d_{ji}$. For $\alpha\in\mathbb N^m$ put

$$
|\alpha|=\sum_{i=1}^m\alpha_i,\qquad
(d_j)_\alpha=\prod_{i=1}^m\ \prod_{r=0}^{\alpha_i-1}(d_{ji}-r)\in K,
$$

where empty products are $1$. Then there are $\alpha^{(0)},\ldots,\alpha^{(n-1)}\in\mathbb N^m$ with $|\alpha^{(s)}|\le s$ for $0\le s<n$ such that

$$
\det\bigl((d_j)_{\alpha^{(s)}}\bigr)_{0\le s<n,\;1\le j\le n}\ne0 .
$$

The characteristic of $K$ is arbitrary. The choice of the $\alpha^{(s)}$ depends on the points $d_1,\ldots,d_n$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)

## Proof depends on

- [Rows of successive powers](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/vandermonde-matrices/rows-of-successive-powers.md), for the Vandermonde matrix of the linear forms $L_j=\sum_{i=1}^md_{ji}t_i$ in $K[t_1,\ldots,t_m]$; its determinant is not zero if the $L_j$ are pairwise distinct (`Matrix.det_vandermonde_ne_zero_iff` in Mathlib, for an integral domain)
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the linearity of the determinant in each row
- The expansion of a power of a sum by multinomial coefficients (`Finset.sum_pow_eq_sum_piAntidiag` in Mathlib)

## Expansion

Source check: compare the choice of rows with the Vandermonde argument in the monomial case of the proof of Theorem 3 in the article cited below.

## Related results

- [Pan's theorem on generalized factorial matrices](../../../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde.md), for the determinant with $m=1$ and the rows $\alpha^{(s)}=s$

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727; in [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), monomial case of the proof of Theorem 3, pp. 4–5: background, for the Vandermonde argument.
- The statement for points of $K^m$ over any field and its proof are derived here.
