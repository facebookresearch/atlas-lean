# Bulk transport of the Dyson interpolation observable

**Lemma (Bourgade, Proposition 2.11).** For each integer $N\ge3$, let $H_N$ be a real symmetric $N\times N$ matrix with independent centered upper-triangular entries. Write $\sigma_{ij}^2=\mathbb E[(H_N)_{ij}^2]$. Assume $\sum_{i=1}^N\sigma_{ij}^2=1$ for each $j$, and $a/N\le\sigma_{ij}^2\le b/N$ for all $i,j$, for fixed constants $0<a\le b$. Assume there is a constant $c>0$ such that $\mathbb P(|\sqrt N(H_N)_{ij}|>s)\le c^{-1}\exp(-s^c)$ for every $i,j,N$ and $s>0$. Let $G_N$ be a GOE matrix of dimension $N$, with independent centered Gaussian upper-triangular entries of variance $1/N$ off the diagonal and $2/N$ on the diagonal.

Write $\lambda(0)$ and $\mu(0)$ for the ordered spectra of $H_N$ and $G_N$. For $\nu\in[0,1]$ and $k\in\{1,\ldots,N\}$, start the ordered Dyson eigenvalue dynamics at $x_k^{(\nu)}(0)=(1-\nu)\lambda_k(0)+\nu\mu_k(0)$. For $t>0$ the dynamics are

$$
\mathrm d x_k^{(\nu)}(t)=\sqrt{\frac{2}{N}}\,\mathrm d B_k(t)+\left(\frac1N\sum_{\substack{1\le j\le N\\j\ne k}}\frac{1}{x_k^{(\nu)}(t)-x_j^{(\nu)}(t)}-\frac12 x_k^{(\nu)}(t)\right)\mathrm dt,
$$

where $B_1,\ldots,B_N$ are independent standard Brownian motions, independent of the initial spectra and shared by all interpolation parameters. For $\nu\in(0,1)$ and $z\in\mathbb C$ with $\operatorname{Im}z>0$, define

$$
 u_k^{(\nu)}(t)=e^{t/2}\partial_\nu x_k^{(\nu)}(t),\qquad f_t^{(\nu)}(z)=e^{-t/2}\sum_{k=1}^N\frac{u_k^{(\nu)}(t)}{x_k^{(\nu)}(t)-z}.
$$

Set $z_t=z\cosh(t/2)+\sqrt{z^2-4}\sinh(t/2)$, where the square root is analytic off $[-2,2]$ and asymptotic to $z$ at infinity. Fix a constant $C_0>0$ sufficiently large in terms of the entry bounds, and set $\varphi_N=\exp(C_0(\log\log N)^2)$. For each fixed sufficiently small $\kappa>0$ and every $D>0$, there is a threshold $N_0$ independent of $\nu\in(0,1)$. For every $N\ge N_0$ and each fixed $\nu\in(0,1)$, with probability at least $1-N^{-D}$,

$$
\bigl|f_t^{(\nu)}(z)-f_0^{(\nu)}(z_t)\bigr|\le\frac{\varphi_N^{30}}{N\operatorname{Im}z}
$$

simultaneously for $0<t<1$ and $z=E+i\eta$ with $|E|<2-\kappa$ and $\varphi_N^2/N<\eta<1$. The event may depend on $\nu$.

## Depends on

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)

## Sources

- P. Bourgade, *Extreme gaps between eigenvalues of Wigner matrices*, J. Eur. Math. Soc. 24 (2022), 2823–2873, [DOI](https://doi.org/10.4171/JEMS/1141), [author’s copy](https://math.nyu.edu/~bourgade/papers/ExtremeGapUniversality.pdf), Definition 1.1 and (1.1); §1.4, (1.5) and (1.7)–(1.13); §2, (2.2) at $\beta=1$; §2.2, the uniform threshold following (2.18); and §2.4, Proposition 2.11 and its proof, p. 14.
