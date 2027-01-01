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

- Define the imaginary-part counting expression for ordered beta-ensemble eigenvalues $\lambda_1\le\cdots\le\lambda_N$ by $\operatorname{Im}L_N(E)=\pi\bigl(\#\{i:1\le i\le N,\ \lambda_i>E\}-N\int_E^\infty\rho_V(s)\,ds\bigr)$ for real $E$, where $\rho_V$ is the density of the equilibrium measure $\mu_V$ (Bourgade, Lopatto and Zeitouni, 2025, §3.4, p. 183).
- Prove that under the hypotheses of Theorem 1.9 with $\nu=\mu_V$ and the quantile convention of (1.6), the maximum of $\pi\sqrt{\beta/2}\,\rho_V(\gamma_k)N(\lambda_k-\gamma_k)/\log N$ over $\kappa N\le k\le(1-\kappa)N$ is at most $1+\varepsilon$ with probability $1-o(1)$ as $N\to\infty$, for fixed $0<\kappa<1/2$ and $\varepsilon>0$ (Bourgade, Lopatto and Zeitouni, 2025, Corollary 1.10, p. 167).
- Prove that for integers $k\in[0,N-1]$ and $n\ge0$ and real $M\in[n,n+1]$ with $n+2<k<N-(n+2)$, and for $E\in[\gamma_k,\gamma_{k+1})$, the bound $\operatorname{Im}L_N(E)<\pi M$ implies $\lambda_{k-n-2}<\gamma_{k+1}$, and $\operatorname{Im}L_N(E)>\pi M$ implies $\lambda_{k-n+2}>\gamma_k$ (Bourgade, Lopatto and Zeitouni, 2025, (3.25), p. 183).
- Prove that, with $[A,B]$ the support of $\mu_V$, for every $0<\delta<(B-A)/2$, every $\varepsilon>0$ and $M=\pi^{-1}\sqrt{2/\beta}\,(1+\varepsilon)\log N$, the bound $\sup_{A+\delta<E<B-\delta}\operatorname{Im}L_N(E)\le\pi M$ holds with probability $1-o(1)$ (Bourgade, Lopatto and Zeitouni, 2025, Theorem 1.9, p. 167).
- Prove that for $M=\pi^{-1}\sqrt{2/\beta}\,(1+\varepsilon)\log N$ and $n=\lfloor M\rfloor$, with probability $1-o(1)$, every integer $j$ with $\kappa N\le j\le(1-\kappa)N$ satisfies $\lambda_j-\gamma_j<\gamma_{j+n+2}-\gamma_j$ (Bourgade, Lopatto and Zeitouni, 2025, (3.26), p. 183).
- Prove that if $\varepsilon_{j,m}$ is defined by $\gamma_{j+m}-\gamma_j=m(1+\varepsilon_{j,m})/(N\rho_V(\gamma_j))$, then $\sup\varepsilon_{j,m}=o(1)$, the supremum taken over integers $j$ and $m$ with $\kappa N\le j\le(1-\kappa)N$ and $1\le m\le(\kappa/2)\sqrt N$ (Bourgade, Lopatto and Zeitouni, 2025, (3.27), p. 184).
- Prove that, with probability $1-o(1)$, some $k$ with $\kappa N\le k\le(1-\kappa)N$ has $\pi\sqrt{\beta/2}\,\rho_V(\gamma_k)N(\lambda_k-\gamma_k)/\log N\ge1-\varepsilon$ (stated without proof in Bourgade, Lopatto and Zeitouni, 2025, §3.4, p. 184).

For the real symmetric case, isolate the smoothed eigenvalue-statistic comparison of Theorem 5.10 and Lemma 5.8 used in (6.13), the coupled bulk deviation bound (6.14), p. 214, and the use of Corollary 1.10 in (6.15). Bourgade–Lopatto–Zeitouni obtain (6.14) from the eigenvalue relaxation of Proposition 4.1, (4.4), p. 186, and Corollary A.4, p. 217; Proposition 4.1 rests on Bourgade's homogenization theorem and his bound on $\bar u_k$ (*Extreme gaps between eigenvalues of Wigner matrices*, Theorem 3.1 and Lemma 3.4; (4.5)–(4.7)) and on the rigidity estimate (2.9) (Remark 4.2, p. 188). Record these with the probability bound $1-CN^{-D}$ of (4.4).

For the Hermitian case, record the GUE benchmark, the $\beta=2$ coupled eigenvalue estimate and the Hermitian matching and smoothed eigenvalue-statistic comparison, with the joint mixed real/imaginary entry moments used in the transfer. The real moment-matching page does not supply these inputs; see Remark 1.13.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), (1.6) and Theorem 1.8(i), pp. 165–166, for the normalization and the two symmetry constants; §6.3, (6.13)–(6.15) and the resulting displayed probability with absolute values, pp. 213–214.
- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), 2823–2873, [DOI](https://doi.org/10.4171/JEMS/1141), read in the [author's copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf): §3.1, Theorem 3.1 and Lemma 3.4, p. 15, as used in Bourgade–Lopatto–Zeitouni (4.5) and (4.7).
