# Independent power series have a basis with increasing leading exponents

Let $K$ be a field, let $m,n\ge1$, and let $\preceq$ be a [monomial order](../../../../ideals-and-constructions/gr-bner-bases/monomial-order.md) on the exponents in $\mathbb N^m$. For a nonzero series $g\in K[[x_1,\dots,x_m]]$ let $d(g)\in\mathbb N^m$ be the least exponent, for $\preceq$, at which $g$ has a nonzero coefficient; it exists, as $\preceq$ is a well-order.

If $f_1,\dots,f_n\in K[[x_1,\dots,x_m]]$ are linearly independent over $K$, then there is an invertible $n\times n$ matrix $A$ over $K$ such that the series

$$
g_j=\sum_{i=1}^n f_iA_{ij}\qquad(1\le j\le n)
$$

are nonzero and $d(g_1)\prec d(g_2)\prec\dots\prec d(g_n)$. In particular the exponents $d(g_j)$ are pairwise distinct.

There is no condition on the characteristic of $K$.

## Depends on

- [Monomial order](../../../../ideals-and-constructions/gr-bner-bases/monomial-order.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), over $K$

## Proof depends on

None.

## Expansion

Compare the elimination with the reduction to distinct leading exponents in the cited article.

## Related results

- [A polynomial basis with distinct least exponents](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/vanishing-orders-of-shifted-power-sums/distinct-least-exponents.md): the case of polynomials in one variable, with more conditions on the coefficients.

## Sources

- Alin Bostan and Philippe Dumas, *Wronskians and linear independence*, *The American Mathematical Monthly* **117** (2010), no. 8, 722–727, doi:10.4169/000298910X515785: background, for the reduction to distinct leading exponents.
- The statement in this form and its proof are derived here.
