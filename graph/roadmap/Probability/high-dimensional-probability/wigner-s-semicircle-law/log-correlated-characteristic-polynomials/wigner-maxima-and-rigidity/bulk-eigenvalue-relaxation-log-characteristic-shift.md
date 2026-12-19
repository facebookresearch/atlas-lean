# Bulk eigenvalue relaxation with a log-characteristic shift

**Lemma (Bourgade–Lopatto–Zeitouni, Proposition 4.1, with the Ornstein–Uhlenbeck normalization restored).** For each integer $N\ge3$, let $H_N$ be a real symmetric $N\times N$ Wigner matrix: its upper-triangular entries are independent and centered, with variance $1/N$ off the diagonal and $b/N$ on the diagonal for a fixed $b>0$. Assume uniform subexponential tails: some $c>0$ satisfies $\mathbb P(|\sqrt N(H_N)_{ij}|>s)\le c^{-1}\exp(-s^c)$ for all entries, all $N$, and all $s>0$. Let $G_N$ be a GOE matrix with off-diagonal variance $1/N$ and diagonal variance $2/N$.

Let $\lambda(t)$ and $\mu(t)$ be the ordered eigenvalue processes started at the spectra of $H_N$ and $G_N$, respectively. For $y=\lambda$ and $y=\mu$, and each $k\in\{1,\ldots,N\}$, use the same standard Brownian motion $B_k$ in the two equations

$$
\mathrm d y_k(t)=\sqrt{\frac{2}{N}}\,\mathrm d B_k(t)+\left(\frac1N\sum_{\substack{1\le j\le N\\j\ne k}}\frac{1}{y_k(t)-y_j(t)}-\frac12 y_k(t)\right)\mathrm dt,\qquad t>0,
$$

where $B_1,\ldots,B_N$ are independent of one another and of the initial spectra. The noise coefficient is the real-symmetric normalization of the matrix flow, with $B_k$ of variance $t$ at time $t$.

Write $\rho_{\mathrm{sc}}(x)=(2\pi)^{-1}\sqrt{4-x^2}$ on $[-2,2]$ and zero elsewhere, set $m_{\mathrm{sc}}(z)=\int_{-2}^2\rho_{\mathrm{sc}}(x)/(x-z)\,\mathrm dx$ for $\operatorname{Im}z>0$, and define $\gamma_k\in[-2,2]$ by $\int_{-2}^{\gamma_k}\rho_{\mathrm{sc}}(x)\,\mathrm dx=k/N$. For a real spectrum $a=(a_1,\ldots,a_N)$, write

$$
L_N^a(z)=\sum_{j=1}^N\log(z-a_j)-N\int_{-2}^2\log(z-x)\rho_{\mathrm{sc}}(x)\,\mathrm dx,\qquad \operatorname{Im}z>0,
$$

using the principal logarithm. Fix $0<\kappa<2$. For $E\in[-2+\kappa,2-\kappa]$ and $t>0$, put

$$
E_t=E\cosh(t/2)+i\sqrt{4-E^2}\sinh(t/2),\qquad S_t(E)=\frac{\operatorname{Im}\bigl(L_N^{\lambda(0)}(E_t)-L_N^{\mu(0)}(E_t)\bigr)}{N\operatorname{Im}m_{\mathrm{sc}}(E_t)}.
$$

Set $\varphi_N=\exp((\log\log N)^2)$. For each $\varepsilon,D>0$, there is a constant $C>0$, allowed to depend on $\kappa,\varepsilon,D$ and the fixed entry bounds, such that for every sufficiently large $N$, each deterministic $t\in(\varphi_N^C/N,1)$ and $E\in[-2+\kappa,2-\kappa]$, and each $k\in\{1,\ldots,N\}$ with $\gamma_k\in[-2+\kappa,2-\kappa]$,

$$
\mathbb P\left(\left|e^{t/2}\bigl(\lambda_k(t)-\mu_k(t)\bigr)-S_t(E)\right|>\frac{N^{1+\varepsilon}\max\{|E-\gamma_k|,N^{-1}\}}{N^2t}\right)\le C N^{-D}.
$$

The shift for the unscaled displacement is $e^{-t/2}S_t(E)$: since $\operatorname{Im}m_{\mathrm{sc}}(E_t)=e^{-t/2}\pi\rho_{\mathrm{sc}}(E)$, this is the same numerator divided by $N\pi\rho_{\mathrm{sc}}(E)$.

Bourgade’s proof controls the rescaled interpolation derivative $u_k^{(\nu)}(t)=e^{t/2}\partial_\nu x_k^{(\nu)}(t)$. The interpolation has endpoints $x_k^{(0)}(t)=\lambda_k(t)$ and $x_k^{(1)}(t)=\mu_k(t)$, so the negative integral of $u_k^{(\nu)}(t)$ over $\nu\in[0,1]$ is $e^{t/2}(\lambda_k(t)-\mu_k(t))$. The homogenization profile $\bar u_k(t)$ therefore approximates this rescaled displacement. It is a weighted sum of the initial differences $\lambda_j(0)-\mu_j(0)$, with weights given by the imaginary parts of $(\gamma_j-(\gamma_k)_t)^{-1}$ divided by $N\operatorname{Im}m_{\mathrm{sc}}((\gamma_k)_t)$, where $(\gamma_k)_t$ is the characteristic $E_t$ started at $E=\gamma_k$. The spatial estimate bounds the change in this profile when $k$ is replaced by the index of the quantile nearest $E$. To compare that profile with $S_t(E)$, expand the difference of the initial logarithms to first order around the GOE eigenvalues. Rigidity and the local semicircle law control the quadratic remainder and the error from replacing the GOE eigenvalues by their quantiles and $E_t$ by the characteristic of the nearest quantile, including in the normalizing factor.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Definition 1.1 and (1.4)–(1.6); §2.2, (2.6), whose fixed coefficient in the exponent is absorbed into the time-cutoff exponent $C$ here; (2.3) and §4.1, (4.3), for the Stieltjes transform along the characteristic; §4.1, matrix-flow normalization (4.1), Proposition 4.1, (4.4), p. 186, and proof (4.5)–(4.13). The printed (4.4) and (4.5) omit $e^{t/2}$ on the displacement; the comparison of the homogenization profile with $S_t(E)$ in (4.6)–(4.13) is unchanged.
- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), 2823–2873, [DOI](https://doi.org/10.4171/JEMS/1141), [author’s copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf), (2.2) for the Brownian coefficient at $\beta=1$; §3.1, (3.1), Theorem 3.1 and Lemma 3.4, p. 15, for the homogenization profile and its spatial estimate. The printed Theorem 3.1 omits $e^{t/2}$ on the displacement: the rescaled derivative in §1.4, (1.7)–(1.11), and the factor in (3.30), p. 23, give the normalization above.
