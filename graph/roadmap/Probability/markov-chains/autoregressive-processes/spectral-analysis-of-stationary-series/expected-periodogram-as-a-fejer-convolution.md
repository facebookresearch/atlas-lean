# Expected periodogram as a Fejér convolution

Let $(X_t)_{t\in\mathbb Z}$ be a real, mean-zero, weakly stationary process with absolutely summable autocovariance $\gamma(h)=\mathbb E[X_{t+h}X_t]$. Use frequency $\nu$ in cycles per observation and write

$$
S(\nu)=\sum_{h\in\mathbb Z}\gamma(h)e^{-2\pi i h\nu},\qquad
I_n(2\pi\nu)=\frac1n\left|\sum_{t=1}^n X_t e^{-2\pi i t\nu}\right|^2.
$$

For every integer $n\ge 1$ and every real $\nu$, the mean of this periodogram is

$$
\begin{aligned}
\mathbb E I_n(2\pi\nu)
&=\sum_{|h|<n}\left(1-\frac{|h|}{n}\right)\gamma(h)e^{-2\pi i h\nu}\\
&=\int_{-1/2}^{1/2} K_{n-1}(\nu-u)S(u)\,du,
\end{aligned}
$$

where $K_{n-1}(x)=n^{-1}\left|\sum_{r=0}^{n-1}e^{-2\pi i r x}\right|^2$ is the Fejér kernel of period one.

## Depends on

- [Asymptotic distribution of the periodogram](asymptotic-distribution-of-the-periodogram.md) for the normalization of $I_n$.
- [Discrete-time Fourier transform](../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/dtft.md) for $S$.
- [The Fejér kernel](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel.md)

## Proof depends on

- [Inversion of the discrete-time Fourier transform](../../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/dtft-inversion.md)
- [The Fejér kernel as a squared modulus](../../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-kernel-eq-of-real.md)

## Sources

- D. Percival, [*Spectral Analysis of Time Series*, Chapter 6: *Periodogram and Other Direct Spectral Estimators*](https://faculty.washington.edu/dbp/s520/PDFs/06-for-printing-2017.pdf), Stat/EE 520, University of Washington, Spring 2017, slides VI-1–2, VI-4, VI-20–21 and VI-35–37 (absolutely summable autocovariance, unit sampling interval, observations numbered from 1 here).
