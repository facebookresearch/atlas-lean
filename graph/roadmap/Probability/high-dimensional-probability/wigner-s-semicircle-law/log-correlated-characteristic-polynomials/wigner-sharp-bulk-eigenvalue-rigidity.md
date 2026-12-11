# Sharp constant for maximal bulk eigenvalue deviations of Wigner matrices

Let $H_N$ be a [Wigner family with subexponential entry tails](subexponential-wigner-matrix-family.md), with $\beta=1$ in the real symmetric class and $\beta=2$ in the complex Hermitian class. Write $\lambda_1\le\cdots\le\lambda_N$ for its eigenvalues and $\gamma_{k,N}$ for the [midpoint semicircle quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), so the semicircle mass to the left of $\gamma_{k,N}$ is $(k-1/2)/N$. For every $0<\delta<1/2$,

$$
\max_{\substack{1\le k\le N\\\delta N\le k\le(1-\delta)N}}
\frac{\pi\rho_{\mathrm{sc}}(\gamma_{k,N})\,N\,|\lambda_k-\gamma_{k,N}|}
     {\sqrt{2/\beta}\,\log N}
\xrightarrow{\mathbb P}1.
$$

This concerns the **maximum** of the normalized absolute displacements over the bulk, not convergence of each normalized displacement to the constant. The one-index deviation scale appearing in this normalization is $\sqrt{2/\beta}\,\log N/(\pi N\rho_{\mathrm{sc}}(\gamma_{k,N}))$.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Classical semicircle eigenvalue locations](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

- [A weakly Gaussian-divisible Wigner family matching entry moments](wigner-weak-gaussian-moment-matching.md)
- [Homogenization of coupled Dyson Brownian motion](../dyson-bm-bulk-and-edge-universality/dyson-bm-homogenization-and-fixed-energy-relaxation.md)
- [Leading bulk log-characteristic maximum for one-cut beta-ensembles](one-cut-beta-ensemble-leading-log-maximum.md)

## Expansion

Add the counting-to-quantile comparison of §3.4 and the log-gas extremal-deviation input there (Corollary 1.10). Isolate the smoothed eigenvalue-statistic comparison of Theorem 5.10 and Lemma 5.8 used in (6.13), and the coupled bulk deviation bound (6.14).

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (1.6) and Theorem 1.8(i), pp. 165–166, for the normalization and the two symmetry constants; §6.3, (6.13)–(6.15) and the resulting displayed probability with absolute values, pp. 213–214.
