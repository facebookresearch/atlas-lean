# Aizenman–Sims–Starr scheme for spherical mixed p-spin models

Chen's spherical Aizenman–Sims–Starr scheme bounds the lower limit of the free energy of the spherical mixed $p$-spin model from below by a cavity functional of the Gibbs measure of $N$ coordinates of a system of size $M + N$, up to errors that vanish as $\delta \to 0$ and $M \to \infty$.

For $N \ge 1$ let $S_N = \{\sigma \in \mathbb{R}^N : \|\sigma\| = \sqrt N\}$, with normalized surface measure $\lambda_N$. Let $\xi(x) = \sum_{p \ge 1} \beta_p^2 x^p$ with $\beta_p \ge 0$ and $\sum_{p \ge 1} 2^p \beta_p^2 < \infty$. The *mixed $p$-spin spherical Hamiltonian* is

$$H_N(\sigma) = \sum_{p \ge 1} \beta_p H_{N,p}(\sigma), \qquad H_{N,p}(\sigma) = \frac{1}{N^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

with i.i.d. standard Gaussian $g_{i_1, \dots, i_p}$, so that $\mathbb{E} H_N(\sigma^1) H_N(\sigma^2) = N \xi(R_{1,2})$ for the overlap $R_{1,2} = N^{-1} \sum_{i \le N} \sigma^1_i \sigma^2_i$. Its partition function is $Z_N = \int_{S_N} \exp H_N(\sigma)\, d\lambda_N(\sigma)$.

For $M, N \ge 1$ let $(z(\sigma) = (z_1(\sigma), \dots, z_M(\sigma)) : \sigma \in S_N)$ and $(y(\sigma) : \sigma \in S_N)$ be two independent families of centered Gaussian random variables, independent of all the other randomness, with

$$\mathbb{E} z_i(\sigma^1) z_{i'}(\sigma^2) = \delta_{i,i'}\, \xi'(R_{1,2}), \qquad \mathbb{E} y(\sigma^1) y(\sigma^2) = \theta(R_{1,2}), \qquad \theta(x) = x\xi'(x) - \xi(x).$$

Let $G_{M,N}$ be the Gibbs measure on $S_N$, with reference measure $\lambda_N$, of the Hamiltonian

$$H_{M,N}(\sigma) = \sum_{p \ge 1} \frac{\beta_p}{(M+N)^{(p-1)/2}} \sum_{1 \le i_1, \dots, i_p \le N} g_{i_1, \dots, i_p}\, \sigma_{i_1} \cdots \sigma_{i_p},$$

and let $\langle \cdot \rangle_{M,N}$ be its Gibbs average. Let $\nu_M$ be the standard Gaussian probability measure on $\mathbb{R}^M$ and, for $\delta > 0$, $A_\delta = \{\varepsilon \in \mathbb{R}^M : M \le \|\varepsilon\|^2 \le M(1 + \delta)\}$.

**Theorem (Chen, Theorem 2.1).** For every $\delta > 0$ and $M \ge 1$,

$$\liminf_{N \to \infty} \frac1N \mathbb{E} \log Z_N \ge \frac1M \liminf_{N \to \infty} \Bigl(\mathbb{E} \log \int_{S_M} \bigl\langle \exp \varepsilon \cdot z(\sigma) \bigr\rangle_{M,N}\, d\lambda_M(\varepsilon) - \mathbb{E} \log \bigl\langle \exp \sqrt M\, y(\sigma) \bigr\rangle_{M,N}\Bigr) - \delta \xi'(1) + \frac1M \log \nu_M(A_\delta).$$

## Depends on

- [Gibbs measure and cavity fields for the spherical mixed p-spin model](spherical-cavity-fields.md): $Z_N$, $G_{M,N}$, $z$ and $y$.
- [Multivariate normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md): the standard law $\nu_M$.

## Proof depends on

- [Fixed-block lower bound for the spherical free energy](spherical-free-energy-block-bound.md)
- [Gaussian shell bound for a spherical exponential average](gaussian-shell-exponential-bound.md)
- [Gaussian correction for the spherical cavity Gibbs measure](spherical-cavity-gibbs-correction.md)
- [Slicing spherical measure into cavity coordinates](spherical-cavity-coordinate-slicing.md)
- [Lower bound for the spherical cavity partition integral](spherical-cavity-partition-bound.md)
- [Gaussian density comparison on the cavity shell](spherical-cavity-density-comparison.md)
- [Regression calibration is exact for a log-linear risk](../../../Probability/linear-models-multivariate/logistic-negative-log-likelihood-convexity-gradi/measurement-error-in-logistic-regression/integral-exp-affine-gaussian-real.md): the exponential moment of a normal variable.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): averages over $\varepsilon$ and $\sigma$ in either order.
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): integrability of the logarithms.

## Remarks

The source's claims beyond the statement above. "Note that a standard large deviation result yields $\lim_{M \to \infty} M^{-1} \log \nu_M(A_\delta) = 0$ for every $\delta > 0$." "If we replace the measure space $(S_N, \lambda_N)$ by $(\Sigma_N, \mu_N)$ and ignore the error term $-\delta\xi'(1) + M^{-1} \log \nu_M(A_\delta)$ in (2.4), then Theorem 2.1 gives the A.S.S. scheme for the Ising spin glass model with general mixed $p$-spin interactions (see e.g. Section 15.8 [18])", where $\mu_N$ is the uniform probability measure on $\Sigma_N = \{-1, +1\}^N$ (§2). For the Ising model see [Aizenman–Sims–Starr extended variational cavity principle](aizenman-sims-starr-extended-variational-principle.md).

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580): §1 (the model (1.1)–(1.2)) and §2, (2.1)–(2.3), Theorem 2.1 and Lemmas 2.2–2.6.
