# Leading terms and the determinant of derivatives

Let $K$ be a field, let $m,n\ge1$, and let $\preceq$ be a [monomial order](../../../../ideals-and-constructions/gr-bner-bases/monomial-order.md) on the exponents in $\mathbb N^m$. For a nonzero series $g\in K[[x_1,\dots,x_m]]$ let $d(g)$ be the least exponent, for $\preceq$, at which $g$ has a nonzero coefficient, and let $\operatorname{in}(g)$ be the term of $g$ at $d(g)$, with its coefficient.

Let $g_1,\dots,g_n$ be nonzero series, let $\alpha^{(0)},\dots,\alpha^{(n-1)}\in\mathbb N^m$ be arbitrary, and let $\Delta_s$ be the iterated formal partial derivative of multi-index $\alpha^{(s)}$; the partial derivatives can be taken in any order, as the coefficients of the result depend on the multi-index only. Put

$$
D=\sum_{j=1}^n d(g_j),\qquad N=\sum_{s=0}^{n-1}\alpha^{(s)},\qquad W=\det\bigl(\Delta_s(g_j)\bigr),\qquad W_0=\det\bigl(\Delta_s(\operatorname{in}(g_j))\bigr),
$$

with the rows $0\le s<n$ and the columns $1\le j\le n$ in both determinants.

1. If $D-N\in\mathbb N^m$, then $W_0=c\,x^{D-N}$ for some $c\in K$, possibly $0$. Otherwise $W_0=0$.
2. The coefficient of $x^\gamma$ in $W$ is $0$ for every $\gamma\in\mathbb N^m$ with $\gamma+N\prec D$. If $D-N\in\mathbb N^m$, then the coefficient of $x^{D-N}$ in $W$ is the number $c$ of item 1.

In particular $W_0\ne0$ implies $W\ne0$.

There is no condition on the characteristic of $K$, and the exponents $d(g_j)$ need not be distinct. A derivative can kill $\operatorname{in}(g_j)$ and not $g_j$; this does not change the coefficient in item 2.

## Depends on

- [Monomial order](../../../../ideals-and-constructions/gr-bner-bases/monomial-order.md)
- [Iterated partial derivative of a multivariate power series](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)

## Proof depends on

- [The coefficient shift for one formal partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/coefficient-of-a-first-partial.md), for the coefficients of $\Delta_s(g_j)$
- [Formal partial derivatives commute](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/pderiv-pderiv.md), for the independence of the order of the derivatives
- The coefficient of a product of two power series is the sum over the finitely many decompositions of the exponent into two summands (`MvPowerSeries.coeff_mul` in Mathlib); iterated over $n$ factors, it gives the coefficients of the products in $W$ and $W_0$
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for writing $W$ and $W_0$ as sums of products

## Expansion

Compare the statement with the reduction to distinct leading exponents in the cited article.

## Related results

- [Factorial-weighted coefficient of an iterated partial derivative](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/factorial-smul-coeff-iterated-pderiv.md), for the same coefficients multiplied by factorials
- In Mathlib, `MvPowerSeries.lexOrder_mul` and `MvPowerSeries.coeff_mul_of_add_lexOrder` concern the least exponent and its coefficient in a product, for the lexicographic order only; the proof here does not use them

## Sources

- Alin Bostan and Philippe Dumas, *Wronskians and linear independence*, *The American Mathematical Monthly* **117** (2010), no. 8, 722–727, doi:10.4169/000298910X515785: background, for the comparison with the leading terms.
- The statement in this form and its proof are derived here.
