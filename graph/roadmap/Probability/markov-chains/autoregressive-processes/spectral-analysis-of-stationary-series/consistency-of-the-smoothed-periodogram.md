# Consistency and asymptotic variance of smoothed periodogram estimators

Averaging the periodogram over a growing but vanishing band of neighbouring Fourier frequencies yields a consistent spectral density estimator whose variance is proportional to the sum of squared weights.

**Theorem (discrete spectral average estimators).** Let $(X_t)$ be a mean-zero linear process as in the periodogram theorem with $\sum_j |\psi_j| |j|^{1/2} < \infty$ and $\mathbb{E}Z_t^4 < \infty$, with spectral density $f$. Let $m_n \to \infty$ with $m_n/n \to 0$, and weights $W_n(k) = W_n(-k) \ge 0$, $|k| \le m_n$, with $\sum_{|k| \le m_n} W_n(k) = 1$ and $\sum_{|k| \le m_n} W_n(k)^2 \to 0$. For $\omega \in [0, \pi]$ let $g(n, \omega)$ be the Fourier frequency closest to $\omega$ and

$$
\hat f(\omega) = \frac{1}{2\pi} \sum_{|k| \le m_n} W_n(k)\, I_n\bigl(g(n, \omega) + 2\pi k/n\bigr).
$$

Then $\mathbb{E}\hat f(\omega) \to f(\omega)$ uniformly in $\omega \in [0,\pi]$, and

$$
\frac{\operatorname{Var}\hat f(\omega)}{\sum_{|k| \le m_n} W_n(k)^2} \to \begin{cases} f(\omega)^2, & 0 < \omega < \pi, \\ 2 f(\omega)^2, & \omega = 0, \text{ and } \omega = \pi \text{ along even } n, \end{cases}
$$

so that $\hat f(\omega) \to f(\omega)$ in mean square for every $\omega \in [0, \pi]$.

## Expansion

The remaining steps concern the variance:

- Use the fourth moment of the innovations to bound the covariance of periodogram ordinates by $O(n^{-1})$ uniformly over distinct Fourier frequencies in $[0,\pi]$. Obtain uniform variance asymptotics for the individual ordinates, including the endpoints when present.
- Assemble the variance of the weighted average at scale $\sum_k W_n(k)^2$. Account for coincident ordinates under reflection about $0$ for all $n$ and about $\pi$ for even $n$. At $\pi$ for odd $n$, bound the variance for mean-square consistency without prescribing a limit for the variance ratio.

## Depends on

- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md)

## Proof depends on

- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md)
- [Thomson's multitaper spectral estimator](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/thomson-multitaper-spectral-estimator.md)
- [Mean and autocovariance of a two-sided linear process](autocovariance-of-a-two-sided-linear-process.md)
- [Convolution theorem for the discrete-time Fourier transform](../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/dtft-l1-conv.md) for the spectrum of the filter applied to white noise.
- [Continuity in real frequency](../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/continuous-dtft-real.md) for the variation of the spectrum across the averaging band.
- [Expected periodogram as a Fejér convolution](expected-periodogram-as-a-fejer-convolution.md) with $\nu=\omega/(2\pi)$ and $S(\nu)=2\pi f(\omega)$.
- [Cesàro–Fourier means are convolutions with the Fejér kernel](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/cesaro-mean-eq-fejer-convolution.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md) for uniform control of the bias of the individual ordinates.
- [Diagonal and off-diagonal terms in the variance of a finite sum](../../../moments/variances-and-covariances/centering-and-variance-of-finite-sums/variance-sum-eq-sum-variance-add.md)
- [Bias–variance decomposition of the mean squared error](../../../statistical-estimation/bias-and-mean-squared-error-of-estimators/mean-squared-error-eq-variance-add-sq-bi.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 10.4.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
