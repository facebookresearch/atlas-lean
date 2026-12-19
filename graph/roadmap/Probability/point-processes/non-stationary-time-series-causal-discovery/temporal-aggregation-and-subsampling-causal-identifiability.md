# Non-identifiability and equivalence classes under temporal subsampling of Gaussian VAR(1)

Subsampling a stationary Gaussian causal $\mathrm{VAR}(1)$ process every $k \ge 2$ steps maps $(A, \Sigma_\varepsilon)$ to $(A^k, \sum_{r=0}^{k-1} A^r \Sigma_\varepsilon (A^r)^\top)$, inducing subsampled innovations that are in general correlated and non-unique micro-level transition matrices whenever distinct pairs share the same $(A^k, \Sigma_\eta)$.

Let $(X_t)_{t \in \mathbb{Z}}$ follow a stable $\mathbb{R}^d$-valued causal $\mathrm{VAR}(1)$ process without instantaneous effects ($B_0 = 0$),

$$
X_t = A X_{t-1} + \varepsilon_t,
$$

where $(\varepsilon_t)_{t \in \mathbb{Z}}$ are i.i.d. centered **Gaussian** innovations $\varepsilon_t \sim \mathcal{N}(0, \Sigma_\varepsilon)$ with diagonal positive definite covariance $\Sigma_\varepsilon$ and spectral radius $\rho(A) < 1$. Fix a subsampling rate $k \ge 2$ and consider the subsampled process $Y_m = X_{km}$ ($m \in \mathbb{Z}$).

Iterating the recursion $k$ times yields

$$
Y_m = A^k Y_{m-1} + \eta_m, \qquad \eta_m = \sum_{r=0}^{k-1} A^r \varepsilon_{km - r},
$$

where $(\eta_m)_{m \in \mathbb{Z}}$ is an i.i.d. centered Gaussian innovation sequence with covariance matrix

$$
\Sigma_\eta = \sum_{r=0}^{k-1} A^r \Sigma_\varepsilon (A^r)^\top.
$$

Consequently:

1. **Induced contemporaneous correlation.** Even though the micro-level innovations $\varepsilon_t$ have independent coordinates, the subsampled innovations $\eta_m$ are in general not spatially independent (Gong et al. 2015, Section 3.3).
2. **Gaussian subsampling non-uniqueness.** Because the stationary law of the Gaussian $\mathrm{VAR}(1)$ process $(Y_m)$ is completely determined by $(A^k, \Sigma_\eta)$, any two distinct micro-level parameter pairs $(A_1, \Sigma_{\varepsilon, 1}) \ne (A_2, \Sigma_{\varepsilon, 2})$ yielding the same $(A_1^k, \Sigma_{\eta, 1}) = (A_2^k, \Sigma_{\eta, 2})$ induce identical subsampled distributions. (By contrast, Gong et al. 2015, Section 3.2, Theorem 2, show that if the innovation coordinates are mutually independent and all non-Gaussian, the system is stable and the innovation distributions satisfy their condition A2, then, for a known $k$ and as the sample size tends to infinity, $A$ is identified from the subsampled data up to sign changes of its columns, and uniquely if its diagonal entries are constrained to be positive or if every innovation distribution is asymmetric; if $A$ has full rank, nonzero diagonal entries and a weakly connected graph, $A$ is identified uniquely for odd $k$ and up to sign for even $k$.)

## Depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)

## Proof depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)

## Sources

- M. Gong, K. Zhang, B. Schölkopf, D. Tao, and P. Geiger, *Discovering temporal causal relations from subsampled data*, Proceedings of the 32nd International Conference on Machine Learning (ICML 2015), PMLR 37 (2015), 1898–1906, [PMLR](https://proceedings.mlr.press/v37/gongb15.html), Section 2 and Section 3.
- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer (2005), [DOI:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1), Chapter 11, Section 11.6.
