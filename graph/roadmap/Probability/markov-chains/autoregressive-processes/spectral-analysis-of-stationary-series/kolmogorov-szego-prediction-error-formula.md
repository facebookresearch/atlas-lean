# Kolmogorov–Szegő formula for the one-step prediction error

The variance of the one-step prediction error for the best linear predictor of a stationary process from its infinite past equals $2\pi$ times the geometric mean of its spectral density, so the process is deterministic exactly when $\log f$ is not integrable.

**Theorem (Kolmogorov–Szegő formula).** Let $(X_t)_{t \in \mathbb{Z}}$ be a zero-mean weakly stationary process with spectral distribution $F$ on $(-\pi, \pi]$, and write $F(d\lambda) = f(\lambda)\, d\lambda + F_s(d\lambda)$ with $F_s$ singular with respect to Lebesgue measure. The one-step prediction error variance from the infinite past, $\sigma^2 = \mathbb{E}|X_{t+1} - P_{\overline{\operatorname{sp}}\{X_s : s \le t\}} X_{t+1}|^2$, satisfies

$$
\sigma^2 = 2\pi \exp\Bigl( \frac{1}{2\pi} \int_{-\pi}^{\pi} \log f(\lambda)\, d\lambda \Bigr),
$$

with the convention that the right side is $0$ when $\int \log f = -\infty$. In particular $(X_t)$ is deterministic ($\sigma^2 = 0$) if and only if $\int_{-\pi}^{\pi} \log f(\lambda)\, d\lambda = -\infty$.

## Expansion

For a finite measure $\mu$ on $(-\pi,\pi]$, write

$$
D(\mu) = \inf_{n \ge 0,\; c \in \mathbb{C}^n}
  \int_{(-\pi,\pi]} \left|1 - \sum_{j=1}^n c_j e^{-ij\lambda}\right|^2 \, \mu(d\lambda).
$$

The remaining results are the prediction identity $\sigma^2 = D(F)$, invariance under the singular part $D(F) = D(f\,d\lambda)$, and Szegő's formula for $D(f\,d\lambda)$ as $2\pi$ times the geometric mean of $f$, including the zero value when $\int \log f = -\infty$.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Wiener–Masani–Wilson multivariate spectral factorization theorem](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/wiener-masani-wilson-spectral-factorization.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [An order-preserving bijection including the endpoints](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/extended-logarithm-as-an-order-isomorphism/an-order-preserving-bijection-including-the-endp.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Wiener–Masani–Wilson multivariate spectral factorization theorem](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/wiener-masani-wilson-spectral-factorization.md)
- [Cramér spectral representation of stationary processes](cramer-spectral-representation-of-stationary-processes.md)
- [Distance to a subspace as the norm of the projection residual](../../../../Analysis/hilbert-spaces/derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md)
- [Distance to a set and its closure](distance-to-a-set-and-its-closure.md)
- [Isometries preserve distance to a set](isometries-preserve-distance-to-a-set.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 5.8.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
- G. Szego, "Beitrage zur Theorie der Toeplitzschen Formen", *Mathematische Zeitschrift*, 1920, Section 5, <https://doi.org/10.1007/bf01199955>.
