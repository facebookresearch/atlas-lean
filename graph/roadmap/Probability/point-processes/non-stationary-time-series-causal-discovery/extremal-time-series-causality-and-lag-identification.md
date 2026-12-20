# Causal tail coefficient for heavy-tailed time series

In stationary heavy-tailed time series (no moment assumptions), directional extremal causality over an extremal delay $p \ge 1$ is quantified by the time-series causal tail coefficient $\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p)$ taking the maximum future rank inside the conditional expectation.

Let $(\mathbf{X}, \mathbf{Y}) = ((X_t, Y_t))_{t \in \mathbb{Z}}$ be a strictly stationary bivariate discrete-time stochastic process with continuous marginal cumulative distribution functions $F_X$ and $F_Y$ and regularly varying upper tails of index $\alpha > 0$. For an extremal delay $p \in \mathbb{N} = \{1, 2, \dots\}$, the **causal tail coefficient for time series** from $\mathbf{X}$ to $\mathbf{Y}$ with extremal delay $p$ is defined as

$$
\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p) = \lim_{u \to 1^-} \mathbb{E}\Bigl[\max\bigl\{F_Y(Y_0), F_Y(Y_1), \dots, F_Y(Y_p)\bigr\} \;\Big|\; F_X(X_0) > u\Bigr] \in [0, 1],
$$

whenever the limit exists. When instantaneous effects ($\tau = 0$) are excluded, the **strictly lagged causal tail coefficient** for $p \ge 1$ is

$$
\Gamma^{\mathrm{time}, -0}_{\mathbf{X} \to \mathbf{Y}}(p) = \lim_{u \to 1^-} \mathbb{E}\Bigl[\max\bigl\{F_Y(Y_1), \dots, F_Y(Y_p)\bigr\} \;\Big|\; F_X(X_0) > u\Bigr] \in [0, 1].
$$

The coefficient $\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p)$ is invariant under strictly increasing transformations of the margins, and $\Gamma^{\mathrm{time}, -0}_{\mathbf{X} \to \mathbf{Y}}(p) \le \Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p) \le \Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p+1)$. In the heavy-tailed $\mathrm{VAR}(q)$ model of Bodik, Paluš and Pawlas (a stable bivariate $\mathrm{VAR}(q)$ with non-negative coefficients and i.i.d. innovations $\varepsilon^X_t, \varepsilon^Y_t$ regularly varying of index $\alpha > 0$; no moments are assumed), the coefficients of the causal representation $X_t = \sum_{i \ge 0} a_i \varepsilon^X_{t-i} + \sum_{i \ge 0} c_i \varepsilon^Y_{t-i}$, $Y_t = \sum_{i \ge 0} b_i \varepsilon^Y_{t-i} + \sum_{i \ge 0} d_i \varepsilon^X_{t-i}$ are assumed to satisfy $\sum_{i \ge 0} a_i^{\alpha - \delta} < \infty$, and likewise for $b_i$, $c_i$ and $d_i$, for some $\delta > 0$; this assumption ensures almost-sure summability of these sums and stationarity.

## Depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)
- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Proof depends on

- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)
- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Sources

- J. Bodik, M. Paluš, and Z. Pawlas, *Causality in extremes of time series*, Extremes 27 (2024), 67–121, [DOI:10.1007/s10687-023-00479-5](https://doi.org/10.1007/s10687-023-00479-5), Section 1.2 (Eq. 3) and Section 2.
