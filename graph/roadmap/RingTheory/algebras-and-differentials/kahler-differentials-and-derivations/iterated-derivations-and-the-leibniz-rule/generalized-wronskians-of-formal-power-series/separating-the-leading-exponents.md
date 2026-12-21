# Separating the leading exponents by an invertible column change

Let $K$ be a field of characteristic zero and let $m,n\ge1$. For a nonzero series in $K[[x_1,\ldots,x_m]]$, its leading exponent is the lexicographically least vector in $\mathbb N^m$ with nonzero coefficient, comparing the first coordinate first.

If $f_1,\ldots,f_n$ in this ring are linearly independent over $K$, there is an invertible $n\times n$ matrix $A$ over $K$ for which the series

$$
g_j=\sum_{i=1}^n f_i A_{ij}\qquad(1\le j\le n)
$$

are all nonzero and their leading exponents are pairwise distinct.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Formal differentiation in one chosen variable](../../../../formal-power-series/partial-derivatives-of-multivariate-power-series/formal-partial-derivative/first-partial-as-a-derivation.md), for the ambient series and their exponent vectors.
- [Monomial order](../../../../ideals-and-constructions/gr-bner-bases/monomial-order.md), using the lexicographic order on the finite list of variables.
- [Inverse of a square matrix](../../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md), for the invertible matrix $A$.
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- Gaussian elimination on the coefficient columns by invertible swaps and scalar column additions, choosing a least remaining pivot exponent at each stage (Lemma 2, p. 3, and its use in Theorem 3, p. 4).

## Sources

- Alin Bostan and Philippe Dumas, [*Wronskians and linear independence*](https://arxiv.org/pdf/1301.6598v1), arXiv:1301.6598v1 (24 January 2013), Lemma 2 and equation (1), p. 3, for the column convention; proof of Theorem 3, final paragraph on p. 4, for the multivariate conclusion and the least-exponent convention. The characteristic-zero hypothesis records the setting of Theorem 3; the column elimination itself does not use it.
- For the leading exponent of a nonzero series, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` defines [`MvPowerSeries.lexOrder`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/LexOrder.lean#L31-L39 "MvPowerSeries.lexOrder") using the minimum of the support in lexicographic order.
- The [arXiv record](https://arxiv.org/abs/1301.6598) gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*The American Mathematical Monthly* **117** (2010), no. 8, 722–727](https://doi.org/10.4169/000298910X515785) (not read; unverified).
