# Asymptotic normality of the Whittle estimator

Approximating the Gaussian likelihood of a stationary series by a sum over Fourier frequencies of periodogram-to-spectrum ratios gives the Whittle estimator, which has the same asymptotic normal law as maximum likelihood.

**Theorem (Whittle; Hannan).** Let $(X_t)$ be a causal invertible ARMA($p,q$) process driven by i.i.d. noise with mean zero and variance $\sigma^2$, with parameter $\beta = (\phi, \theta)$ in the interior of a compact set of causal invertible parameters without common zeros, and spectral density $\sigma^2 g(\lambda; \beta)/(2\pi)$, $g(\lambda; \beta) = |\theta(e^{-i\lambda})|^2 / |\phi(e^{-i\lambda})|^2$. Let $\hat\beta_n$ minimize

$$
\bar\sigma_n^2(\beta) = \frac{1}{n}\sum_{j} \frac{I_n(\omega_j)}{g(\omega_j; \beta)}
$$

over Fourier frequencies $\omega_j = 2\pi j/n \in (-\pi, \pi]$. Then $\hat\beta_n \to \beta$ almost surely, $\bar\sigma_n^2(\hat\beta_n) \to \sigma^2$, and

$$
\sqrt{n}\,(\hat\beta_n - \beta) \rightsquigarrow N\bigl(0, W(\beta)^{-1}\bigr), \qquad W(\beta) = \frac{1}{4\pi}\int_{-\pi}^{\pi} \nabla_\beta \log g(\lambda; \beta)\, \nabla_\beta \log g(\lambda; \beta)^\top d\lambda,
$$

the same limit as the Gaussian maximum likelihood estimator.

## Expansion

The node needs: uniform convergence of $\bar\sigma_n^2(\beta)$ to $\sigma^2\frac{1}{2\pi}\int g(\lambda;\beta_0)/g(\lambda;\beta)d\lambda$ over the compact parameter set, via ergodic theorems for weighted periodogram sums; identifiability by Jensen's inequality and Kolmogorov's formula ($\int\log g = 0$ for causal invertible models); a central limit theorem for integrated periodogram functionals $n^{1/2}\frac{1}{n}\sum_j h(\omega_j)(I_n(\omega_j) - 2\pi f(\omega_j))$, whose limit variance in the score direction simplifies because the fourth-cumulant term vanishes for derivatives of $\log g$; and a Taylor expansion of the score.

## Related results

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md) for the first-order autoregressive example.

## Depends on

- [Causality and invertibility criteria for ARMA processes](../arma-models-and-autoregressive-inference/causality-and-invertibility-of-arma-processes.md) for the polynomial conventions and the causal and invertible parameter domain.
- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md) for the definition and normalization of $I_n$.

## Proof depends on

- [Kolmogorov–Szegő formula for the one-step prediction error](kolmogorov-szego-prediction-error-formula.md)
- [Circle mean of the log modulus of a zero-free analytic function](../../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/circle-mean-of-the-log-modulus-without-zeros.md) for the logarithmic normalization of the spectral shape in the identifiability step.

## Sources

- P. Whittle, "Estimation and information in stationary time series", *Arkiv för Matematik*, 1953, Section 3, <https://doi.org/10.1007/bf02590998> (not read; unverified).
- E. J. Hannan, "The asymptotic theory of linear time-series models", *Journal of Applied Probability*, 1973, Theorems 1 and 2, <https://doi.org/10.1017/s0021900200042145> (not read; unverified).
- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Section 10.8, <https://doi.org/10.1007/978-1-4419-0320-4> (not read; unverified).
