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

## Proof depends on

- [Geweke frequency-domain (spectral) Granger causality](geweke-spectral-granger-causality.md)
- [Geweke's additive decomposition of total linear dependence](geweke-time-domain-dependence-decomposition.md)
- [Wiener–Masani–Wilson multivariate spectral factorization theorem](wiener-masani-wilson-spectral-factorization.md)

## Expansion

Decompose into three sub-lemmas: (1) Szegő–Kolmogorov–Wiener–Masani identity applied to the marginal process $X_t$ giving $\frac{1}{2\pi}\int_{-\pi}^{\pi} \log\det S_{XX}(\omega)\,d\omega = \log\det\Sigma_{XX}^r$; (2) verification that $\widetilde{H}_{11}(0) = I_{d_1}$ so $g(z) = \det\widetilde{H}_{11}(z)$ is analytic on a neighborhood of the closed unit disc with $g(0) = 1$; (3) Jensen's formula on the unit disc giving $\frac{1}{2\pi}\int_{-\pi}^{\pi} \log|g(e^{-i\omega})|^2\,d\omega = 2\sum_{|z_r|<1} \log(1/|z_r|) \ge 0$, vanishing iff $g$ has no zeros in $|z| < 1$.

## Sources

- J. Geweke, "Measurement of linear dependence and feedback between multiple time series", *Journal of the American Statistical Association* 77(378) (1982), 304–313, Section 3, Equation (3.9), [doi:10.1080/01621459.1982.10477803](https://doi.org/10.1080/01621459.1982.10477803).
- L. Barnett and A. K. Seth, "The MVGC multivariate Granger causality toolbox: A new approach to Granger-causal inference", *Journal of Neuroscience Methods* 223 (2014), 50–68, Section 2.2 and Appendix A, [doi:10.1016/j.jneumeth.2013.10.018](https://doi.org/10.1016/j.jneumeth.2013.10.018).
