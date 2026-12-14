# Multivariate cross-spectral density matrix and complex coherency

The cross-spectral density matrix of a weakly stationary multichannel time series is the matrix Fourier transform of its autocovariance sequence, and normalizing its off-diagonal entries defines complex coherency.

Let $\{X_t\}_{t \in \mathbb{Z}}$ be a $d$-channel real-valued zero-mean weakly stationary time series whose autocovariance sequence $\Gamma(h) = \mathbb{E}[X_t X_{t-h}^{\mathsf{T}}]$, with $\Gamma(-h) = \Gamma(h)^{\mathsf{T}}$ and $\Gamma$ nonnegative definite, is absolutely summable: $\sum_{h=-\infty}^{\infty} \|\Gamma(h)\| < \infty$, where $\|\cdot\|$ is the elementwise sup norm. Let $S : \mathbb{R} \to \mathbb{C}^{d \times d}$ be its [cross-spectral density matrix](cross-spectral-density-matrix.md),

$$
S(\omega) = \sum_{h=-\infty}^{\infty} \Gamma(h)\,e^{-i\omega h} \qquad (\omega \in \mathbb{R}),
$$

and, for channels $i$ and $j$, $C_{ij}(\omega) = S_{ij}(\omega)\big/\sqrt{\operatorname{Re} S_{ii}(\omega)\,\operatorname{Re} S_{jj}(\omega)}$ their [complex coherency](complex-coherency.md). Then $S$ is continuous, $2\pi$-periodic, Hermitian ($S(\omega)^H = S(\omega)$) and conjugate-symmetric ($S(-\omega) = \overline{S(\omega)}$).

## Sources

- D. R. Brillinger, *Time Series: Data Analysis and Theory*, Classics in Applied Mathematics 36, SIAM, 2001, Section 2.5, [doi:10.1137/1.9780898719246](https://doi.org/10.1137/1.9780898719246).
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Section 11.6, [doi:10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4).
