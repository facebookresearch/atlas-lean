# Wiener–Masani–Wilson multivariate spectral factorization theorem

Every integrable positive-semidefinite spectral density matrix satisfying the Paley–Wiener–Szegő log-determinant condition admits a unique minimum-phase causal spectral factor, enabling nonparametric spectral Granger causality directly from multitaper cross-spectra.

**Theorem (Wiener–Masani 1957; Wilson 1972).** Let $S : [-\pi, \pi] \to \mathbb{C}^{d \times d}$ be an integrable Hermitian positive-semidefinite matrix-valued function ($S \in L^1([-\pi, \pi]; \mathbb{C}^{d \times d})$, $S(-\omega) = \overline{S(\omega)}$) satisfying the multivariate Paley–Wiener–Szegő condition

$$
\frac{1}{2\pi}\int_{-\pi}^{\pi} \log\det S(\omega)\,d\omega > -\infty.
$$

Then there exists a unique **minimum-phase (outer) spectral factor** $\Psi(z) = \sum_{k=0}^{\infty} \Psi_k z^k$ in the matrix Hardy space $H^2(\mathbb{D}; \mathbb{C}^{d \times d})$ with real coefficient matrices $\Psi_k \in \mathbb{R}^{d \times d}$, $\Psi_0$ real upper-triangular with strictly positive diagonal entries, and $\det\Psi(z) \ne 0$ for all $|z| < 1$, such that the boundary values $\Psi(e^{-i\omega})$ satisfy

$$
S(\omega) = \Psi(e^{-i\omega})\,\Psi(e^{-i\omega})^H \qquad \text{for a.e. } \omega \in [-\pi, \pi],
$$

and $\det(\Psi_0 \Psi_0^{\mathsf{T}}) = \exp\bigl(\frac{1}{2\pi}\int_{-\pi}^{\pi} \log\det S(\omega)\,d\omega\bigr)$. Setting $H(\omega) = \Psi(e^{-i\omega}) \Psi_0^{-1}$ and $\Sigma = \Psi_0 \Psi_0^{\mathsf{T}} \succ 0$ recovers the canonical transfer-and-innovation factorization $S(\omega) = H(\omega)\Sigma H(\omega)^H$ with $H_0 = I_d$, which Wilson's Newton iteration computes quadratically for smooth positive-definite $S$.

## Depends on

- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)

## Proof depends on

- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)
- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Expansion

Decompose into four sub-results: (1) multivariate Wold decomposition of a regular weakly stationary process into its innovation subspace and deterministic component; (2) Kolmogorov–Wiener–Masani prediction-error determinant formula $\log\det\Sigma = \frac{1}{2\pi}\int_{-\pi}^{\pi} \log\det S(\omega)\,d\omega$; (3) uniqueness of the outer factor $\Psi \in H^2$ normalized by positive-diagonal upper-triangular $\Psi_0$; (4) local quadratic convergence of Wilson's spectral-factorization Newton update $\Psi_{n+1} = \Psi_n [\Psi_n^{-1} S \Psi_n^{-H} + I_d]_+$.

## Sources

- N. Wiener and P. Masani, "The prediction theory of multivariate stochastic processes, I: The regularity condition", *Acta Mathematica* 98 (1957), 111–150, Theorem 7.13, [doi:10.1007/BF02404472](https://doi.org/10.1007/BF02404472).
- G. T. Wilson, "The factorization of matricial spectral densities", *SIAM Journal on Applied Mathematics* 23(4) (1972), 420–426, [doi:10.1137/0123044](https://doi.org/10.1137/0123044).
- M. Dhamala, G. Rangarajan and M. Ding, "Estimating Granger causality from Fourier and wavelet transforms of time series data", *Physical Review Letters* 100 (2008), 018701, [doi:10.1103/PhysRevLett.100.018701](https://doi.org/10.1103/PhysRevLett.100.018701).
