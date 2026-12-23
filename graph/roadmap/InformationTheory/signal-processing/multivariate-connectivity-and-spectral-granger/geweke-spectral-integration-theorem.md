# Geweke's spectral Granger integration identity and minimum-phase criterion

Averaging Geweke's spectral Granger causality across frequencies is always bounded above by the time-domain Granger causality $F_{Y \to X}$, achieving exact equality whenever the orthogonalized intrinsic transfer block $\widetilde{H}_{11}(z)$ is minimum-phase on the unit disc.

**Theorem (Geweke 1982; Barnett–Seth 2014).** Let $Z_t = (X_t^{\mathsf{T}}, Y_t^{\mathsf{T}})^{\mathsf{T}}$ be a stable causal $\mathrm{MVAR}(p)$ process with innovation covariance $\Sigma \succ 0$ and orthogonalized intrinsic transfer block $\widetilde{H}_{11}(z) = H_{11}(z) + H_{12}(z)\Sigma_{21}\Sigma_{11}^{-1}$ (analytic on $|z| \le 1$ with $\widetilde{H}_{11}(0) = I_{d_1}$). Assume $\det\widetilde{H}_{11}(e^{-i\omega}) \ne 0$ for a.e. $\omega \in [-\pi, \pi]$. Then:

1. **Pointwise nonnegativity and spectral integration inequality:** $f_{Y \to X}(\omega) \ge 0$ for every $\omega \in [-\pi, \pi]$ where $\det\widetilde{H}_{11}(\omega) \ne 0$, and

$$
\frac{1}{2\pi}\int_{-\pi}^{\pi} f_{Y \to X}(\omega)\,d\omega = F_{Y \to X} - \frac{1}{2\pi}\int_{-\pi}^{\pi} \log\bigl|\det \widetilde{H}_{11}(e^{-i\omega})\bigr|^2\,d\omega \le F_{Y \to X}.
$$

2. **Exact Geweke spectral decomposition equality:** Equality

$$
\frac{1}{2\pi}\int_{-\pi}^{\pi} f_{Y \to X}(\omega)\,d\omega = F_{Y \to X}
$$

holds if and only if $\det\widetilde{H}_{11}(z) \ne 0$ for every $|z| < 1$ (minimum-phase / outer condition on the intrinsic subsystem, which holds in particular whenever $H_{12}(z) \equiv 0$ or the $Y$-block polynomial $A_{22}(z)$ is itself stable under $\Sigma_{12} = 0$).

## Depends on

- [Geweke frequency-domain (spectral) Granger causality](geweke-spectral-granger-causality.md)
- [Geweke's additive decomposition of total linear dependence](geweke-time-domain-dependence-decomposition.md)
- [Geweke time-domain linear Granger causality and instantaneous feedback](time-domain-geweke-granger-causality.md)

## Proof depends on

- [Geweke frequency-domain (spectral) Granger causality](geweke-spectral-granger-causality.md)
- [Geweke's additive decomposition of total linear dependence](geweke-time-domain-dependence-decomposition.md)
- [Wiener–Masani–Wilson multivariate spectral factorization theorem](wiener-masani-wilson-spectral-factorization.md)
- [A complete subspace has an orthogonal projection](../../../Analysis/hilbert-spaces/of-complete-space.md): prediction from the closed linear span of the past of $X$.
- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md): positive definiteness of the spectrum at each frequency.
- [Adding a positive semidefinite matrix does not decrease the determinant](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/minkowski-s-determinant-inequality/det-le-det-add.md): comparison of the intrinsic and total spectra of $X$.
- [Stability and causal moving-average representation of MVAR(p)](mvar-causality-and-companion-stability.md): the power series for $H$ on a disc of radius greater than one and the normalization $H(0)=I$.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): $g(z) = \det\widetilde{H}_{11}(z)$ as a polynomial in the entries of the intrinsic block.
- [Integrating the logarithm around a circle](../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/circle-integrability-of-a-meromorphic-logarithmi/integrating-the-logarithm-around-a-circle.md): integrability of $\log|g|$ even at boundary zeros.
- [Jensen's formula](../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/jensen-formula.md): the unit-circle mean for $g(0)=1$, with interior zeros counted with multiplicity and boundary zeros contributing zero.

## Expansion

Complete the marginal Szegő–Kolmogorov–Wiener–Masani step: for the normalized outer factor $\Psi$ of $S_{XX}$, identify $\Psi(0)\Psi(0)^{\mathsf{T}}$ with the error covariance $\Sigma_{XX}^r$ for one-step linear prediction of $X_t$ from its own past. Verify the vector-block equality criterion against a source that allows zeros on $|z| = 1$.

## Sources

- J. Geweke, "Measurement of linear dependence and feedback between multiple time series", *Journal of the American Statistical Association* 77(378) (1982), 304–313, Section 3, Equation (3.9), [doi:10.1080/01621459.1982.10477803](https://doi.org/10.1080/01621459.1982.10477803).
- L. Barnett and A. K. Seth, "The MVGC multivariate Granger causality toolbox: A new approach to Granger-causal inference", *Journal of Neuroscience Methods* 223 (2014), 50–68, Section 2.2 and Appendix A, [doi:10.1016/j.jneumeth.2013.10.018](https://doi.org/10.1016/j.jneumeth.2013.10.018).
- V. Solo, *State Space Methods for Granger-Geweke Causality Measures*, preprint [arXiv:1501.04663v1](https://arxiv.org/abs/1501.04663v1) (2015), §3, Theorem II, p. 10, for the marginal log-determinant identity in the state-space submodel, and §5.3, (5.5)–(5.7), p. 14, for the intrinsic transfer block.
- L. Barnett and A. K. Seth, *Detectability of Granger causality for subsampled continuous-time neurophysiological processes*, preprint [arXiv:1606.08644v2](https://arxiv.org/abs/1606.08644v2) (2016), §2.1, (23)–(24) and footnote 6, p. 5, for the spectral statistic and a sufficient condition requiring nonvanishing on the closed disc, not for the open-disc equivalence.
- The Mathlib community, *Mathlib* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`MeromorphicOn.circleIntegrable_log_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrability/Log.lean#L119-L120) and [`AnalyticOnNhd.circleAverage_log_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/JensenFormula.lean#L368-L372), for integrability and Jensen's formula, respectively.
