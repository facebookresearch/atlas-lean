# Free-energy stability under a spherical mixed p-spin perturbation

**Lemma (Chen, §3, p. 9).** Fix coefficients $(\beta_p)_{p\ge 1}$ with $\beta_p\ge 0$ and $\sum_{p\ge 1}2^p\beta_p^2<\infty$, and a sequence $u=(u_p)_{p\ge 1}$ with $1\le u_p\le 2$. Define $\xi(r)=\sum_{p\ge 1}\beta_p^2r^p$ for $r\in[-1,1]$.

For each integer $N\ge 1$, let $S_N=\{\sigma\in\mathbb R^N:\|\sigma\|=\sqrt N\}$ with normalized surface measure $\lambda_N$, and write $R(\sigma,\tau)=N^{-1}\sigma\cdot\tau$ for $\sigma,\tau\in S_N$. Let $H_N$ be the centered Gaussian spherical mixed $p$-spin Hamiltonian with covariance $N\xi(R(\sigma,\tau))$. For each $p\ge 1$, let $H'_{N,p}$ be a centered Gaussian pure $p$-spin Hamiltonian on $S_N$ with covariance $N R(\sigma,\tau)^p$. Take the $H'_{N,p}$ mutually independent and independent of $H_N$, and set

$$H_N^{\mathrm{pert}}(\sigma)=N^{-1/8}\sum_{p\ge 1}\frac{u_p}{2^p}H'_{N,p}(\sigma).$$

Write $Z_N=\int_{S_N}\exp(H_N(\sigma))\,d\lambda_N(\sigma)$ and $Z_N^{\mathrm{pert}}=\int_{S_N}\exp(H_N(\sigma)+H_N^{\mathrm{pert}}(\sigma))\,d\lambda_N(\sigma)$. Let $\mathbb E$ denote expectation over all Gaussian randomness. Then

$$\lim_{N\to\infty}\frac{\mathbb E\log Z_N^{\mathrm{pert}}-\mathbb E\log Z_N}{N}=0.$$

Consequently, $N^{-1}\mathbb E\log Z_N$ and $N^{-1}\mathbb E\log Z_N^{\mathrm{pert}}$ have the same limsup and the same liminf. If either sequence has a limit, the other has the same limit.

## Sources

- W.-K. Chen, “The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models,” *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §1, p. 2, equations (1.1)–(1.2) and the covariance identity following them; §3, p. 9, the display defining $H_N^{\mathrm{pert}}$ under “The A.S.S. scheme for the perturbed Hamiltonian” and the assertion immediately following it that the perturbation leaves the limit in (1.3) unchanged.
