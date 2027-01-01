# Generalized Wronskian for a choice of mixed partial derivatives

Let $K$ be a field, let $m,n\geq 1$, and let $f_1,\ldots,f_n$ belong to $K[[x_1,\ldots,x_m]]$. For each row $s=0,\ldots,n-1$, choose a multi-index $\alpha^{(s)}\in\mathbb N^m$ satisfying

$$ |\alpha^{(s)}|=\sum_{i=1}^m\alpha^{(s)}_i\leq s. $$

Write $\Delta_s=\partial_{x_1}^{\alpha^{(s)}_1}\cdots\partial_{x_m}^{\alpha^{(s)}_m}$ for the corresponding iterated ordinary formal partial derivative; $\Delta_0$ is the identity. The **generalized Wronskian** for this choice of rows is the formal power series

$$ \det\bigl(\Delta_s(f_j)\bigr)_{0\leq s<n,\;1\leq j\leq n}. $$

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Iterated partial derivative of a multivariate power series](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for each row operator.
- [Formal partial derivatives commute](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/pderiv-pderiv.md), so the multi-index records multiplicities independently of ordering.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), over the commutative ring of power series.

## Expansion


The row-order bounds give [finitely many admissible mixed-partial row choices](finite-mixed-partial-row-choices.md). In characteristic zero, take nonzero input series whose lexicographically least exponents are pairwise distinct. For a fixed admissible choice of rows, the [falling-factorial formula](generalized-wronskian-of-monomials.md) computes the determinant on their leading monomials. The [leading-monomial lemma](leading-monomial-of-a-generalized-wronskian.md) identifies this determinant as the leading term of the full Wronskian if the determinant on the leading monomials is nonzero. The remaining step, finding an admissible choice that gives a nonzero determinant for an independent family in characteristic zero, belongs to the [nonvanishing theorem](independence-gives-a-nonzero-wronskian.md).

## Related results

- [Wronskian of a finite family of polynomials](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md), for the single-variable polynomial construction.

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://doi.org/10.4169/000298910X515785), *The American Mathematical Monthly* **117** (2010), no. 8, 722–727. In the authors’ [arXiv:1301.6598v1](https://arxiv.org/pdf/1301.6598v1), p. 4, the paragraph preceding (3) credits the construction to A. Ostrowski (1919, their reference [19]); equation (3) and the ensuing determinant give the definition used here.
