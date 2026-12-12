# Bai-Silverstein CLT for linear spectral statistics

Centred linear spectral statistics of sample covariance matrices, without any square-root normalization, converge to a Gaussian vector with mean and covariance given by explicit contour integrals.

**Theorem (Bai and Silverstein).** Let $p/N=c_N\to c\in(0,\infty)$, let $X_N=(X_{ij})_{i\le p,\,j\le N}$ be the upper-left block of one doubly infinite array of independent identically distributed entries with $EX_{11}=0$, $E|X_{11}|^2=1$, and let $T_N$ be nonrandom $p\times p$ nonnegative definite Hermitian matrices with $\sup_N\|T_N\|<\infty$ and empirical spectral distributions $H_N\to H$ weakly. Assume either (real case) the entries are real with $EX_{11}^4=3$ and every $T_N$ is real symmetric, or (complex case) $EX_{11}^2=0$ and $E|X_{11}|^4=2$. Let $B_N=N^{-1}T_N^{1/2}X_NX_N^*T_N^{1/2}$ and let $f_1,\dots,f_k:[0,\infty)\to\mathbb{R}$ be functions each of which coincides, on a real neighbourhood of the interval $\big[\liminf_N\lambda_{\min}^{T_N}\mathbf 1_{(0,1)}(c)(1-\sqrt c)^2,\ \limsup_N\lambda_{\max}^{T_N}(1+\sqrt c)^2\big]$, with a function analytic on an open complex set containing that interval. Define

$$
G_N(f)=\sum_{i=1}^p f(\lambda_i^{B_N})-p\int f\,dF^{c_N,H_N}.
$$

Then $(G_N(f_1),\dots,G_N(f_k))$ converges in distribution to a Gaussian vector $(X_{f_1},\dots,X_{f_k})$. With $\underline m$ the Stieltjes transform of the companion of $F^{c,H}$ and contours enclosing the support of $F^{c,H}$, positively oriented, in the real case

$$
EX_f=-\frac{1}{2\pi i}\oint f(z)\,\frac{c\int\underline m(z)^3t^2(1+t\underline m(z))^{-3}\,dH(t)}{\Big(1-c\int\underline m(z)^2t^2(1+t\underline m(z))^{-2}\,dH(t)\Big)^2}\,dz,
$$

$$
\operatorname{Cov}(X_f,X_g)=-\frac{1}{2\pi^2}\oint\oint\frac{f(z_1)\,g(z_2)}{(\underline m(z_1)-\underline m(z_2))^2}\,\frac{d\underline m(z_1)}{dz_1}\,\frac{d\underline m(z_2)}{dz_2}\,dz_1\,dz_2,
$$

with non-overlapping contours in the covariance; in the complex case the mean is $0$ and the covariance is one half of the real-case expression.

## Expansion

Write $G_N(f)=-\frac1{2\pi i}\oint f(z)\,p\big(m_N(z)-m^0_N(z)\big)dz$ over a contour enclosing the spectrum, where $m_N$ is the Stieltjes transform of the empirical law and $m_N^0$ its deterministic equivalent. Split $p(m_N-m_N^0)$ into a random part $p(m_N-Em_N)$, shown to converge to a Gaussian process on the contour by a martingale CLT on resolvent martingale differences, and a deterministic bias $p(Em_N-m_N^0)$, computed to order $O(1)$. The fourth-moment condition makes the Gaussian-like moment terms cancel. Pages needed: the contour representation, the resolvent martingale decomposition and the martingale central limit theorem.

## Depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Silverstein-Bai generalized Marchenko-Pastur law](silverstein-bai-generalized-marchenko-pastur-law.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Silverstein-Bai generalized Marchenko-Pastur law](silverstein-bai-generalized-marchenko-pastur-law.md)
- [Bai-Silverstein no-eigenvalues-outside-the-support theorem](no-eigenvalues-outside-the-support.md)
- [McLeish's martingale central limit theorem](../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-mc-le.md)

## Sources

- Z. D. Bai and J. W. Silverstein, CLT for linear spectral statistics of large-dimensional sample covariance matrices, Annals of Probability 32(1A) (2004), 553-605, Theorem 1.1(ii)-(iii), equations (1.6)-(1.7), <https://doi.org/10.1214/aop/1078415845>
- Z. Bai and J. W. Silverstein, Spectral Analysis of Large Dimensional Random Matrices, 2nd ed., Springer Series in Statistics, Springer (2010), Chapter 9 (CLT for Linear Spectral Statistics), <https://doi.org/10.1007/978-1-4419-0661-8>
