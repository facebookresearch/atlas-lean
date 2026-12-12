# Multivariate Yule–Walker equations and block-Toeplitz positive definiteness

The lag autocovariances of a stable causal $\mathrm{MVAR}(p)$ process with positive-definite innovations satisfy a block-Toeplitz linear system whose system matrix is symmetric positive definite, uniquely identifying all autoregressive matrices and the innovation covariance.

**Theorem.** Let $\{X_t\}_{t \in \mathbb{Z}}$ be the unique weakly stationary causal solution of a stable $\mathrm{MVAR}(p)$ process with innovation covariance $\Sigma \succ 0$, and let $\Gamma(h) = \mathbb{E}[X_t X_{t-h}^{\mathsf{T}}] \in \mathbb{R}^{d \times d}$ ($\Gamma(-h) = \Gamma(h)^{\mathsf{T}}$) be its lag-$h$ autocovariance matrix. Then:

1. **Multivariate Yule–Walker equations:**

$$
\Gamma(h) = \sum_{k=1}^p A_k\,\Gamma(h - k) \qquad (h \ge 1), \qquad \Sigma = \Gamma(0) - \sum_{k=1}^p A_k\,\Gamma(-k).
$$

2. **Block-Toeplitz invertibility and parameter identification:** The $dp \times dp$ symmetric block-Toeplitz covariance matrix $\boldsymbol{\Gamma}_p = \operatorname{Cov}(\mathbf{X}_{t-1}) = \bigl(\Gamma(j - i)\bigr)_{i,j=1}^p$ (with $(i, j)$ block $\mathbb{E}[X_{t-i} X_{t-j}^{\mathsf{T}}] = \Gamma(j - i)$, so its first block row is $[\Gamma(0), \Gamma(1), \dots, \Gamma(p - 1)]$) is strictly positive definite ($\boldsymbol{\Gamma}_p \succ 0$). Hence $[A_1, \dots, A_p] = [\Gamma(1), \dots, \Gamma(p)]\,\boldsymbol{\Gamma}_p^{-1}$ and $\Sigma$ are uniquely determined by $(\Gamma(0), \dots, \Gamma(p))$.

**Proof sketch.** Post-multiplying $X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t$ by $X_{t-h}^{\mathsf{T}}$ and taking expectations yields part 1 because causality gives $\mathbb{E}[\varepsilon_t X_{t-h}^{\mathsf{T}}] = 0$ for all $h \ge 1$ and $\mathbb{E}[\varepsilon_t X_t^{\mathsf{T}}] = \Sigma$. For part 2, if $c = (c_1^{\mathsf{T}}, \dots, c_p^{\mathsf{T}})^{\mathsf{T}} \in \mathbb{R}^{dp}$ satisfies $c^{\mathsf{T}} \boldsymbol{\Gamma}_p c = \operatorname{Var}(\sum_{j=1}^p c_j^{\mathsf{T}} X_{t-j}) = 0$, let $j_0$ be the smallest index with $c_{j_0} \ne 0$; projecting onto the innovation $\varepsilon_{t - j_0}$ (which is orthogonal to $X_{t - j}$ for all $j > j_0$) forces $c_{j_0}^{\mathsf{T}} \Sigma c_{j_0} = 0$, contradicting $\Sigma \succ 0$. Thus $c = 0$ and $\boldsymbol{\Gamma}_p \succ 0$.

## Depends on

- [Stability and causal moving-average representation of MVAR(p)](mvar-causality-and-companion-stability.md)

## Proof depends on

- [Stability and causal moving-average representation of MVAR(p)](mvar-causality-and-companion-stability.md)

## Related topics

- [Autocorrelation-method linear prediction: Levinson–Durbin recursion and minimum phase](../speech-audio-and-music-computation/autocorrelation-method-linear-prediction-is-minimum-phase.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Section 2.1.4, Equations (2.1.33)–(2.1.39), [doi:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1).
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Section 11.4, [doi:10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4).
