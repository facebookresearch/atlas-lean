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

The node needs: uniform asymptotic unbiasedness of periodogram ordinates at Fourier frequencies, with error controlled by the modulus of continuity of $f$; asymptotic uncorrelatedness of ordinates at distinct Fourier frequencies in $(0, \pi)$, with covariances $O(n^{-1})$ uniformly (using the fourth moment); and assembling the variance of the weighted average, where only diagonal terms survive at rate $\sum W_n(k)^2$. At $\omega = 0$, and at $\omega = \pi$ when $n$ is even (so that $\pi$ is a Fourier frequency), reflection $k \mapsto -k$ maps the band onto itself and $I_n(g + 2\pi k/n) = I_n(g - 2\pi k/n)$, so symmetric weights pair identical ordinates and double the variance. For odd $n$ the reflection about $\pi$ shifts the offsets by one and the endpoint variance depends on how the weights pair up, so that case is excluded.

## Depends on

- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md)

## Proof depends on

- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md)
- [Thomson's multitaper spectral estimator](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/thomson-multitaper-spectral-estimator.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 10.4.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
