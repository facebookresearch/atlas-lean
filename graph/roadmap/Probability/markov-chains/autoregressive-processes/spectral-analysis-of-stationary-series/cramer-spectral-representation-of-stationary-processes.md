# Cramér spectral representation of stationary processes

Every weakly stationary process is a superposition of uncorrelated random harmonic oscillations: a stochastic integral of complex exponentials against an orthogonal-increment process whose variance measure is the spectral distribution.

**Theorem (Cramér representation).** Let $(X_t)_{t \in \mathbb{Z}}$ be a zero-mean weakly stationary process with autocovariance $\gamma(h) = \int_{(-\pi, \pi]} e^{ih\nu}\, F(d\nu)$, $F$ its spectral distribution (a finite measure on $(-\pi, \pi]$, which exists and is unique by Herglotz's theorem). Then there is an orthogonal-increment process $(Z(\nu))_{-\pi \le \nu \le \pi}$ with values in the complex Hilbert space $L^2(\mathbb{P})$, $Z(-\pi) = 0$, $\mathbb{E}Z(\nu) = 0$, mean-square right-continuous, with $\mathbb{E}|Z(\nu) - Z(\lambda)|^2 = F((\lambda, \nu])$ for $\lambda < \nu$, such that

$$
X_t = \int_{(-\pi, \pi]} e^{i t \nu}\, dZ(\nu) \quad \text{almost surely, simultaneously for all } t \in \mathbb{Z}.
$$

The map $X_t \mapsto e^{i t \cdot}$ extends to an isometric isomorphism between the closed linear span of $\{X_t\}$ in $L^2(\mathbb{P})$ (complexified if the process is real) and $L^2(F)$, and for an absolutely summable filter $Y_t = \sum_j \psi_j X_{t-j}$ one has $Y_t = \int e^{it\nu}\psi(e^{-i\nu})\, dZ(\nu)$ with $\psi(z) = \sum_j \psi_j z^j$.

## Expansion

The node needs: the spectral measure $F$ (Herglotz's theorem, available as the discrete-group case of Bochner's theorem); the isometry $T$ from trigonometric polynomials in $L^2(F)$ to the span of the process, extended by continuity using density of trigonometric polynomials in $L^2(F)$; the definition $Z(\nu) = T(\mathbf{1}_{(-\pi, \nu]})$ and verification of orthogonal increments and mean-square right-continuity ($\mathbb{E}|Z(\nu + s) - Z(\nu)|^2 = F((\nu, \nu+s]) \to 0$; no pathwise right-continuous modification is claimed); the stochastic integral $\int g\, dZ = T(g)$ for $g \in L^2(F)$; the identification $T(e^{it\cdot}) = X_t$, which holds almost surely for each $t$ and hence simultaneously since $\mathbb{Z}$ is countable; and the filtering formula by linearity and continuity.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate cross-spectral density matrix and complex coherency](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-cross-spectral-density-matrix.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate cross-spectral density matrix and complex coherency](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-cross-spectral-density-matrix.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 4.8.2, <https://doi.org/10.1007/978-1-4419-0320-4>.
- H. Cramer, "On harmonic analysis in certain functional spaces", *Arkiv for Matematik, Astronomi och Fysik*, 1942, Section 2 (reprinted in Breakthroughs in Statistics, Vol. I (Springer, 1992)), <https://doi.org/10.1007/978-1-4612-0919-5_12>.
