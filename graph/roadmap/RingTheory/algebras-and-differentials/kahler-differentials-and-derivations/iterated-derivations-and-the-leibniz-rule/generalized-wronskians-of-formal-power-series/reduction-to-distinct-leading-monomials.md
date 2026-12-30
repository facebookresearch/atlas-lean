# Reduction to distinct leading monomials

Let $K$ be a field of characteristic zero, let $m,n\geq 1$, and put $R=K[[x_1,\ldots,x_m]]$. For $0\ne g\in R$, let $d(g)\in\mathbb N^m$ be the lexicographically least exponent with nonzero coefficient, comparing coordinates in the order $1,\ldots,m$. Write $\operatorname{in}(g)$ for the term of $g$ at that exponent, including its coefficient.

If $f_1,\ldots,f_n\in R$ are linearly independent over $K$, there is an invertible $n\times n$ matrix $A$ over $K$ such that the series

$$
g_j=\sum_{i=1}^n f_i A_{ij}\qquad (1\leq j\leq n)
$$

are nonzero and the $d(g_j)$ are pairwise distinct. The same $A$ works for all the following comparisons. For each $0\leq s<n$ choose $\alpha^{(s)}\in\mathbb N^m$ with $\sum_{i=1}^m\alpha^{(s)}_i\leq s$, and let $\Delta_s$ be the ordinary mixed formal derivative of multi-index $\alpha^{(s)}$. With rows $0\leq s<n$ and columns $1\leq j\leq n$, one has

$$
\det\bigl(\Delta_s(\operatorname{in}(g_j))\bigr)\ne 0
\quad\Longrightarrow\quad
\det\bigl(\Delta_s(f_j)\bigr)\ne 0
\qquad\text{in }R.
$$

## Depends on

- [Field theory reading route](../../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), over $K$.
- [Monomial order](../../../../ideals-and-constructions/gr-bner-bases/monomial-order.md), here the lexicographic order on $\mathbb N^m$.
- [Generalized Wronskian for a choice of mixed partial derivatives](determinant-of-iterated-partials.md), with the same rows on both sides.

## Proof depends on

- [Iterated partial derivative of a multivariate power series](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for linearity over $K$.
- [Determinant of a linear map](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md), for the change of columns. The matrix product formula over $R$ is `Matrix.det_mul` in Mathlib.
- [Factorial-weighted coefficient of an iterated partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/factorial-smul-coeff-iterated-pderiv.md), for the shift in exponents in each row.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for comparing products of terms. In Mathlib, `MvPowerSeries.lexOrder_mul` and `MvPowerSeries.coeff_mul_of_add_lexOrder` concern the least exponent and its coefficient in a product.

## Expansion

Separate column elimination at the least occupied exponents from the comparison for fixed rows. In the comparison, account for entries where the derivative kills the leading monomial but not the whole series.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. Reduction to distinct leading exponents in the proof of Theorem 3, [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), p. 4 (not read; unverified).
