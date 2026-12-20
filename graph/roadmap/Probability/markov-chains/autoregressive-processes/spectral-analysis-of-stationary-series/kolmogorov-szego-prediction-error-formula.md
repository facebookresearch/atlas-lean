# Kolmogorov–Szegő formula for the one-step prediction error

The variance of the best one-step linear prediction of a stationary process from its infinite past equals $2\pi$ times the geometric mean of its spectral density, so the process is deterministic exactly when $\log f$ is not integrable.

**Theorem (Kolmogorov–Szegő formula).** Let $(X_t)_{t \in \mathbb{Z}}$ be a zero-mean weakly stationary process with spectral distribution $F$ on $(-\pi, \pi]$, and write $F(d\lambda) = f(\lambda)\, d\lambda + F_s(d\lambda)$ with $F_s$ singular with respect to Lebesgue measure. The one-step prediction error variance from the infinite past, $\sigma^2 = \mathbb{E}|X_{t+1} - P_{\overline{\operatorname{sp}}\{X_s : s \le t\}} X_{t+1}|^2$, satisfies

$$
\sigma^2 = 2\pi \exp\Bigl( \frac{1}{2\pi} \int_{-\pi}^{\pi} \log f(\lambda)\, d\lambda \Bigr),
$$

with the convention that the right side is $0$ when $\int \log f = -\infty$. In particular $(X_t)$ is deterministic ($\sigma^2 = 0$) if and only if $\int_{-\pi}^{\pi} \log f(\lambda)\, d\lambda = -\infty$.

## Expansion

The node needs: reduction to the trigonometric moment problem $\sigma^2 = \inf\{\int |1 - \sum_{j \ge 1} c_j e^{-ij\lambda}|^2 F(d\lambda)\}$ over finitely supported $c$, via the Cramér isometry; Szegő's theorem identifying this infimum for absolutely continuous $F$ as $2\pi\exp(\frac{1}{2\pi}\int\log f)$, proved with Jensen's inequality and outer functions in the Hardy space $H^2$ of the disc; and the fact that the singular part $F_s$ does not change the infimum (Kolmogorov). The Wold decomposition connects $\sigma^2$ with the innovation variance.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Wiener–Masani–Wilson multivariate spectral factorization theorem](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/wiener-masani-wilson-spectral-factorization.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Wiener–Masani–Wilson multivariate spectral factorization theorem](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/wiener-masani-wilson-spectral-factorization.md)
- [Cramér spectral representation of stationary processes](cramer-spectral-representation-of-stationary-processes.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 5.8.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
- G. Szego, "Beitrage zur Theorie der Toeplitzschen Formen", *Mathematische Zeitschrift*, 1920, Section 5, <https://doi.org/10.1007/bf01199955>.
