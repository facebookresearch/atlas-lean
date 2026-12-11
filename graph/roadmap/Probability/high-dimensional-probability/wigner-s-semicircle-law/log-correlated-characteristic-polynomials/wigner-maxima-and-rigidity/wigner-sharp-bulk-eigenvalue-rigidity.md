# Sharp constant for maximal bulk eigenvalue deviations of Wigner matrices

Let $H_N$ be a [Wigner family with subexponential entry tails](subexponential-wigner-matrix-family.md), with $\beta=1$ in the real symmetric class and $\beta=2$ in the complex Hermitian class. Write $\lambda_1\le\cdots\le\lambda_N$ for its eigenvalues and $\gamma_{k,N}$ for the [midpoint semicircle quantiles](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md), so the semicircle mass to the left of $\gamma_{k,N}$ is $(k-1/2)/N$. For every $0<\delta<1/2$,

$$
\max_{\substack{1\le k\le N\\\delta N\le k\le(1-\delta)N}}
\frac{\pi\rho_{\mathrm{sc}}(\gamma_{k,N})\,N\,|\lambda_k-\gamma_{k,N}|}
     {\sqrt{2/\beta}\,\log N}
\xrightarrow{\mathbb P}1.
$$

This concerns the **maximum** of the normalized absolute displacements over the bulk. The density factor $\rho_{\mathrm{sc}}(\gamma_{k,N})$ is the weight of index $k$ in the maximum, not a claim about typical one-index fluctuations.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Classical semicircle eigenvalue locations](../../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Semicircle density](../../semicircle-pdfreal.md)

## Proof depends on

- [A weakly Gaussian-divisible Wigner family matching entry moments](wigner-weak-gaussian-moment-matching.md)
- [Leading bulk log-characteristic maximum for one-cut beta-ensembles](one-cut-beta-ensemble-leading-log-maximum.md)

## Expansion

Add the counting-to-quantile comparison of §3.4 and the Gaussian extremal-deviation input from Corollary 1.10. For the real symmetric case, isolate the smoothed eigenvalue-statistic comparison of Theorem 5.10 and Lemma 5.8 used in (6.13), the coupled bulk deviation bound (6.14), p. 214, and the use of Corollary 1.10 in (6.15). Bourgade–Lopatto–Zeitouni obtain (6.14) from the eigenvalue relaxation of Proposition 4.1, (4.4), p. 186, and Corollary A.4, p. 217; Proposition 4.1 rests on Bourgade's homogenization theorem and his bound on $\bar u_k$ (*Extreme gaps between eigenvalues of Wigner matrices*, Theorem 3.1 and Lemma 3.4; (4.5)–(4.7)) and on the rigidity estimate (2.9) (Remark 4.2, p. 188). Record these with the probability bound $1-CN^{-D}$ of (4.4).

For the Hermitian case, record the GUE benchmark, the $\beta=2$ coupled eigenvalue estimate and the Hermitian matching and smoothed eigenvalue-statistic comparison, with the joint mixed real/imaginary entry moments used in the transfer. The real moment-matching page does not supply these inputs; see Remark 1.13.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (1.6) and Theorem 1.8(i), pp. 165–166, for the normalization and the two symmetry constants; §6.3, (6.13)–(6.15) and the resulting displayed probability with absolute values, pp. 213–214.
- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), 2823–2873, [DOI](https://doi.org/10.4171/JEMS/1141), read in the [author's copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf): §3.1, Theorem 3.1 and Lemma 3.4, p. 15, as used in Bourgade–Lopatto–Zeitouni (4.5) and (4.7).
