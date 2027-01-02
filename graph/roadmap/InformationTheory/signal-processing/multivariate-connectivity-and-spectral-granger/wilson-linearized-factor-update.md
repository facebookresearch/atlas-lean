# Wilson’s update solves the linearized spectral-factor equation

Let $d$ be a positive integer, let $S$ be an integrable Hermitian positive-semidefinite $d\times d$ spectral density matrix on $[-\pi,\pi]$, and let $P$ be a measurable complex $d\times d$ matrix function on the same interval that is invertible almost everywhere. Write $*$ for conjugate transpose, $P^{-1}$ for the pointwise inverse, and $I_d$ for the identity matrix. Assume $G=P^{-1}S(P^{-1})^*+I_d$ has square-integrable entries with respect to $d\theta/(2\pi)$. For any constant $R\in\mathbb C^{d\times d}$ with $R+R^*=0$, the update $Q=P([G]_++R)$ satisfies

$$
QP^*+PQ^*=S+PP^*
$$

almost everywhere on $[-\pi,\pi]$. This is the equation obtained by retaining only the terms linear in $Q-P$ in the expansion of $QQ^*=S$.

## Depends on

- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)
- [Wilson’s positive-frequency splitting](wilson-positive-frequency-splitting.md)

## Proof depends on

None.

## Sources

- M. Dhamala, G. Rangarajan, and M. Ding, "Estimating Granger causality from Fourier and wavelet transforms of time series data", Physical Review Letters 100 (2008), 018701, doi:10.1103/PhysRevLett.100.018701, arXiv:0711.2729v1, p. 6, note [26].
