# Cramér spectral representation of stationary processes

Every weakly stationary process is a superposition of uncorrelated random harmonic oscillations: a stochastic integral of complex exponentials against an orthogonal-increment process whose variance measure is the spectral distribution.

**Theorem (Cramér representation).** Let $(X_t)_{t \in \mathbb{Z}}$ be a zero-mean weakly stationary process with autocovariance $\gamma(h) = \int_{(-\pi, \pi]} e^{ih\nu}\, F(d\nu)$, $F$ its spectral distribution (a finite measure on $(-\pi, \pi]$, which exists and is unique by Herglotz's theorem). Then there is an orthogonal-increment process $(Z(\nu))_{-\pi \le \nu \le \pi}$ with values in the complex Hilbert space $L^2(\mathbb{P})$, $Z(-\pi) = 0$, $\mathbb{E}Z(\nu) = 0$, mean-square right-continuous, with $\mathbb{E}|Z(\nu) - Z(\lambda)|^2 = F((\lambda, \nu])$ for $\lambda < \nu$, such that

$$
X_t = \int_{(-\pi, \pi]} e^{i t \nu}\, dZ(\nu) \quad \text{almost surely, simultaneously for all } t \in \mathbb{Z}.
$$

The map $X_t \mapsto e^{i t \cdot}$ extends to an isometric isomorphism between the closed linear span of $\{X_t\}$ in $L^2(\mathbb{P})$ (complexified if the process is real) and $L^2(F)$, and for an absolutely summable filter $Y_t = \sum_j \psi_j X_{t-j}$ one has $Y_t = \int e^{it\nu}\psi(e^{-i\nu})\, dZ(\nu)$ with $\psi(z) = \sum_j \psi_j z^j$.

## Expansion

- Herglotz's theorem on $\mathbb Z$: existence and uniqueness of the finite spectral measure on $(-\pi,\pi]$ for a stationary autocovariance sequence.
- Density of trigonometric polynomials in $L^2(F)$ for arbitrary finite $F$, and the isometric isomorphism from the closed span of the $X_t$ onto $L^2(F)$ sending $X_t$ to $e^{it\cdot}$.
- Existence of a centred, mean-square right-continuous process with orthogonal increments, variance measure $F$ and $Z(-\pi)=0$.
- The stochastic integral on $L^2(F)$, its agreement with the inverse isometry, the simultaneous almost-sure representation and the identity for absolutely summable filters.

## Related results

- [Bochner's theorem for probability measures on $\mathbb R$](../../../characteristic-functions/bochner-s-theorem/bochner.md)

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate cross-spectral density matrix and complex coherency](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-cross-spectral-density-matrix.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [A norm-preserving semilinear map](../../../../Analysis/banach-spaces/normed-spaces/linear-isometries-of-normed-spaces/a-norm-preserving-semilinear-map.md)
- [Fourier coefficients of a measure on the circle](../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate cross-spectral density matrix and complex coherency](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-cross-spectral-density-matrix.md)
- [Isometric extension along maps with dense range](isometric-extension-along-maps-with-dense-range.md)
- [Inner product of two indicators in $L^2$](inner-product-of-two-indicators-in-l2.md)
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [Countable conjunction commutes with almost everywhere](../../../bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 4.8.2, <https://doi.org/10.1007/978-1-4419-0320-4>.
- H. Cramer, "On harmonic analysis in certain functional spaces", *Arkiv for Matematik, Astronomi och Fysik*, 1942, Section 2 (reprinted in Breakthroughs in Statistics, Vol. I (Springer, 1992)), <https://doi.org/10.1007/978-1-4612-0919-5_12>.
