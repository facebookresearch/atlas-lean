# Stability and causal MA(∞) representation of structural VAR processes

An $\mathrm{SVAR}(p)$ process admits a unique weakly stationary causal $\mathrm{MA}(\infty)$ solution $X_t = \sum_{k=0}^\infty \Psi_k \varepsilon_{t-k}$ with absolutely summable structural impulse-response matrices whenever all roots of its characteristic polynomial lie strictly outside the closed unit disk.

Let $d \ge 1$, $p \ge 1$, and consider a $\mathrm{SVAR}(p)$ system $(I_d - B_0) X_t = \sum_{\ell=1}^p B_\ell X_{t-\ell} + \varepsilon_t$ with acyclic instantaneous matrix $B_0$, reduced-form matrices $\Phi_\ell = (I_d - B_0)^{-1} B_\ell$, and i.i.d. zero-mean innovations $(\varepsilon_t)_{t \in \mathbb{Z}}$ having finite nonsingular diagonal covariance $\Sigma_\varepsilon = \operatorname{Cov}(\varepsilon_t)$. Define the reverse characteristic polynomial

$$
\Phi(z) = I_d - \sum_{\ell=1}^p \Phi_\ell z^\ell, \qquad z \in \mathbb{C}.
$$

Assume the **stability condition**

$$
\det\bigl(\Phi(z)\bigr) \ne 0 \qquad \text{for all } z \in \mathbb{C} \text{ with } |z| \le 1
$$

(equivalently, every eigenvalue of the $dp \times dp$ companion matrix has modulus strictly less than $1$). Then:

1. By [Stability and causal moving-average representation of MVAR(p)](../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/mvar-causality-and-companion-stability.md), applied to the reduced-form recursion $X_t = \sum_{\ell=1}^p \Phi_\ell X_{t-\ell} + u_t$ with white noise $u_t = (I_d - B_0)^{-1} \varepsilon_t$, the coefficients of $\Phi(z)^{-1} = \sum_{k=0}^\infty \tilde{\Psi}_k z^k$ satisfy $\tilde{\Psi}_0 = I_d$, $\sum_{k=0}^\infty \|\tilde{\Psi}_k\| < \infty$, and $\tilde{\Psi}_k = \sum_{\ell=1}^{\min(k, p)} \Phi_\ell \tilde{\Psi}_{k-\ell}$ for $k \ge 1$.
2. Setting the structural impulse-response matrices $\Psi_k = \tilde{\Psi}_k (I_d - B_0)^{-1}$, the series

$$
X_t = \sum_{k=0}^\infty \Psi_k \varepsilon_{t-k} = \sum_{k=0}^\infty \tilde{\Psi}_k u_{t-k}
$$

converges in $L^2$ and almost surely for every $t \in \mathbb{Z}$, and defines the unique weakly (and strictly) stationary causal solution of the $\mathrm{SVAR}(p)$ recursion.

## Depends on

- [Stability and causal moving-average representation of MVAR(p)](../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/mvar-causality-and-companion-stability.md)
- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Causal moving-average representation of an AR(1) process](../causal-ar-1-moving-average-representation/ar1-ma-representation.md)
- [Stationary random functions (Slutsky–Khinchin)](../stationary-random-functions/is-stationary.md)

## Proof depends on

- [Stability and causal moving-average representation of MVAR(p)](../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/mvar-causality-and-companion-stability.md)
- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Causal moving-average representation of an AR(1) process](../causal-ar-1-moving-average-representation/ar1-ma-representation.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer (2005), [DOI:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1), Chapter 2, Proposition 2.1 (pp. 15–18) and Section 9.1.
