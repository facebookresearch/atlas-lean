# Positivity of Ghirlanda–Guerra overlap arrays

Every weakly exchangeable positive-semidefinite overlap array satisfying the Ghirlanda–Guerra identities has nonnegative off-diagonal overlaps almost surely.

Let $R=(R_{\ell,\ell'})_{\ell,\ell'\ge1}$ be a weakly exchangeable infinite random symmetric positive-semidefinite array taking values in $[-1,1]$, with $R_{\ell,\ell}=1$ almost surely. Assume that $R$ satisfies the Ghirlanda–Guerra identities: for every $n\ge2$, every bounded measurable function $f$ of $R^n=(R_{\ell,\ell'})_{1\le\ell,\ell'\le n}$, and every bounded measurable $\psi:[-1,1]\to\mathbb R$,

$$
\mathbb E\bigl[f(R^n)\psi(R_{1,n+1})\bigr]
=\frac1n\mathbb E[f(R^n)]\mathbb E[\psi(R_{1,2})]
+\frac1n\sum_{\ell=2}^n\mathbb E\bigl[f(R^n)\psi(R_{1,\ell})\bigr].
$$

**Theorem (Talagrand's positivity principle; Talagrand, 2011, Theorem 12.3.1; Panchenko, 2013, Theorem 2.16).** Almost surely,

$$
R_{\ell,\ell'}\ge0\qquad\text{for every }\ell\ne\ell'.
$$

## Depends on

- [Ghirlanda–Guerra overlap identities](../interpolation-and-cavity-methods/ghirlanda-guerra-identities.md): the exact replica-overlap identity
- [Dovbysh–Sudakov representation of weakly exchangeable overlap arrays](dovbysh-sudakov-overlap-representation.md): conditional i.i.d. Hilbert-ball representation of off-diagonal overlaps
- [Negative-overlap star bound for product measures on a Hilbert ball](negative-overlap-star-bound-for-hilbert-ball-measures.md): dimension-free upper bound on a negative-overlap star

## Proof

Fix $\varepsilon>0$ and put $a=\mathbb P(R_{1,2}\le-\varepsilon)$. The exact Ghirlanda–Guerra identity applied inductively to the negative-overlap star event gives

$$
\mathbb P\bigl(R_{1,\ell}\le-\varepsilon\text{ for }2\le\ell\le n\bigr)
=a\prod_{\ell=2}^{n-1}\frac{\ell-1+a}{\ell}.
$$

If $a>0$, this is asymptotic to a positive constant times $n^{a-1}$. On the other hand, conditionally on the Dovbysh–Sudakov directing measure, the replicas are independent points of a Hilbert unit ball. The negative-overlap star bound makes the same probability $O_\varepsilon((\log n)/n)$, contradicting $n^a/\log n\to\infty$. Thus $a=0$. Taking a countable union over positive rational $\varepsilon$ and replica pairs proves the theorem.

## Sources

- M. Talagrand, *Mean Field Models for Spin Glasses, Volume II: Advanced Replica-Symmetry and Low Temperature*, Springer, 2011, §12.3, Theorem 12.3.1, [doi:10.1007/978-3-642-22253-5](https://doi.org/10.1007/978-3-642-22253-5).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer, 2013, Chapter 2, Theorem 2.16, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
- D. Panchenko, "A note on Talagrand's positivity principle", *Electronic Communications in Probability* 12 (2007), 401–410, proof of Theorem 1, equations (2.6)–(2.8), [doi:10.1214/ECP.v12-1326](https://doi.org/10.1214/ECP.v12-1326).
