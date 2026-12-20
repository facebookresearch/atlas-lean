# Asymptotic distribution of the periodogram

At fixed frequencies the normalized periodogram of a linear process converges to independent exponential variables, so the periodogram is asymptotically unbiased for the spectral density but never consistent.

**Theorem (periodogram asymptotics).** Let $X_t = \sum_{j=-\infty}^\infty \psi_j Z_{t-j}$ with $(Z_t)$ i.i.d., mean zero, variance $\sigma^2 > 0$, $\sum_j |\psi_j| |j|^{1/2} < \infty$, and spectral density $f(\lambda) = (2\pi)^{-1}\sigma^2 |\psi(e^{-i\lambda})|^2$. Let $I_n(\lambda) = n^{-1}\bigl|\sum_{t=1}^n X_t e^{-it\lambda}\bigr|^2$. If $0 < \omega_1 < \dots < \omega_m < \pi$ are fixed with $f(\omega_k) > 0$ and $\omega_{k,n}$ are Fourier frequencies $2\pi j/n$ converging to $\omega_k$, then

$$
\Bigl( \frac{I_n(\omega_{1,n})}{2\pi f(\omega_1)}, \dots, \frac{I_n(\omega_{m,n})}{2\pi f(\omega_m)} \Bigr) \rightsquigarrow (E_1, \dots, E_m),
$$

with $E_1, \dots, E_m$ i.i.d. standard exponential. If in addition $\mathbb{E}Z_t^4 < \infty$, then $\mathbb{E}I_n(\omega_{k,n}) = 2\pi f(\omega_{k,n}) + o(1)$ and $\operatorname{Var} I_n(\omega_{k,n}) = (2\pi f(\omega_{k,n}))^2 + o(1)$; in particular the periodogram is asymptotically unbiased but not consistent.

## Expansion

The node needs: the result for i.i.d. noise first, where the real and imaginary parts of the discrete Fourier transform at distinct nonzero Fourier frequencies below $\pi$ are uncorrelated with variance $\sigma^2/2$ and asymptotically normal by the Lindeberg central limit theorem, so the periodogram is asymptotically $\sigma^2 E$; the approximation $J_X(\lambda) = \psi(e^{-i\lambda}) J_Z(\lambda) + R_n(\lambda)$ with $\max_k \mathbb{E}|R_n(\omega_k)|^2 = O(n^{-1})$ over Fourier frequencies $\omega_k$, using $\sum |\psi_j||j|^{1/2} < \infty$; and the continuous mapping theorem. The moment statements are separate: they need fourth moments (with only second moments the variance of $I_n$ can be infinite, e.g. Student $t_3$ noise) and follow from explicit fourth-moment computations for the DFT.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Thomson's multitaper spectral estimator](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/thomson-multitaper-spectral-estimator.md)
- [Lindeberg–Feller central limit theorem](../../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 10.3.2, <https://doi.org/10.1007/978-1-4419-0320-4>.
