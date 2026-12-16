# Positivity of Ghirlanda–Guerra overlap arrays

Every weakly exchangeable positive-semidefinite overlap array satisfying the Ghirlanda–Guerra identities has nonnegative off-diagonal overlaps almost surely.

Let $R=(R_{\ell,\ell'})_{\ell,\ell'\ge1}$ be a weakly exchangeable infinite random symmetric positive-semidefinite array taking values in $[-1,1]$, with $R_{\ell,\ell}=1$ almost surely. Assume that $R$ satisfies the Ghirlanda–Guerra identities: for every $n\ge2$, every bounded measurable function $f$ of $R^n=(R_{\ell,\ell'})_{1\le\ell,\ell'\le n}$, and every bounded measurable $\psi:[-1,1]\to\mathbb R$,

$$
\mathbb E\bigl[f(R^n)\psi(R_{1,n+1})\bigr]
=\frac1n\mathbb E[f(R^n)]\mathbb E[\psi(R_{1,2})]
+\frac1n\sum_{\ell=2}^n\mathbb E\bigl[f(R^n)\psi(R_{1,\ell})\bigr].
$$

**Theorem (Panchenko, 2013, Theorem 2.16).** Almost surely,

$$
R_{\ell,\ell'}\ge0\qquad\text{for every }\ell\ne\ell'.
$$

## Depends on

- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the exact replica-overlap identity

## Proof depends on

- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](dovbysh-sudakov-overlap-representation.md): conditional i.i.d. Hilbert-ball representation of off-diagonal overlaps

## Sources

- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Chapter 2, Theorem 2.16, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
