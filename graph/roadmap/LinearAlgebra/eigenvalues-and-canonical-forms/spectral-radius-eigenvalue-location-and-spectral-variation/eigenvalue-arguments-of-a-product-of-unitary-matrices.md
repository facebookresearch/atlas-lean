# Eigenvalue arguments of a product of unitary matrices

For a unitary $d\times d$ matrix $W$ with the eigenvalues $e^{i\alpha_1},\dots,e^{i\alpha_d}$, counted with multiplicity and with $\alpha_j\in(-\pi,\pi]$, let $|\alpha|_1(W)\ge\dots\ge|\alpha|_d(W)$ be the numbers $|\alpha_j|$ in decreasing order. They lie in $[0,\pi]$. Then for all unitary $d\times d$ matrices $U$ and $V$ and every $m=1,\ldots,d$

$$
\sum_{j=1}^m|\alpha|_j(UV)\le\sum_{j=1}^m|\alpha|_j(U)+\sum_{j=1}^m|\alpha|_j(V).
$$

## Depends on

- [Spectral theorem for normal matrices](../canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md), for the eigenvalues of a unitary matrix

## Proof depends on

- [Spectral theorem for normal matrices](../canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md), for the exceptional times
- [Cauchy's integral formula for a circle](../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/cauchy-integral-formula-for-a-circle.md), for the spectral projections
- [Vandermonde determinant](../../../Algebra/zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/vandermonde-determinant.md), for the rank of the matrix of the power sums
- [Bessel's inequality](../../../Analysis/hilbert-spaces/separable-hilbert-spaces/bessel-inequality.md), for the weights in the last estimate
- Lifting of a smooth map from an interval to the unit circle to a smooth real argument, $a'=-iz'/z$ (`Real.Angle` and `Complex.arg` in Mathlib; here by integrating $-iz'/z$)

## Expansion

The proof follows the eigenvalues of $Ue^{itH}$ from $t=0$ to $t=1$, where $V=e^{iH}$. A source check compares the statement with the literature on the spectrum of a product of unitary matrices.

## Sources

The statement in this form and its proof are derived here.
