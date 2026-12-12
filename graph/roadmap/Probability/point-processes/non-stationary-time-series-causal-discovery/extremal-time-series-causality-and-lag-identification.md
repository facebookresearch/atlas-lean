# Causal tail coefficient for heavy-tailed time series

In stationary heavy-tailed time series whose second moments may fail to exist ($\alpha \in (0, 2)$), directional extremal causality over a lag horizon $p \ge 0$ is quantified by the time-series causal tail coefficient $\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p)$ taking the maximum future rank inside the conditional expectation.

Let $(\mathbf{X}, \mathbf{Y}) = ((X_t, Y_t))_{t \in \mathbb{Z}}$ be a strictly stationary bivariate discrete-time stochastic process with continuous marginal cumulative distribution functions $F_X$ and $F_Y$ and regularly varying upper tails of index $\alpha > 0$. For a nonnegative integer lag horizon $p \in \mathbb{N} \cup \{0\}$, the **causal tail coefficient for time series** from $\mathbf{X}$ to $\mathbf{Y}$ with extremal delay $p$ is defined as

$$
\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p) = \lim_{u \to 1^-} \mathbb{E}\Bigl[\max\bigl\{F_Y(Y_0), F_Y(Y_1), \dots, F_Y(Y_p)\bigr\} \;\Big|\; F_X(X_0) > u\Bigr] \in [0, 1],
$$

whenever the limit exists. When instantaneous effects ($\tau = 0$) are excluded, the **strictly lagged causal tail coefficient** for $p \ge 1$ is

$$
\Gamma^{\mathrm{time}, -0}_{\mathbf{X} \to \mathbf{Y}}(p) = \lim_{u \to 1^-} \mathbb{E}\Bigl[\max\bigl\{F_Y(Y_1), \dots, F_Y(Y_p)\bigr\} \;\Big|\; F_X(X_0) > u\Bigr] \in [0, 1].
$$

Both coefficients are invariant under strictly increasing marginal transformations and are nondecreasing in $p$. For a heavy-tailed $\mathrm{VAR}(q)$ process with i.i.d. regularly varying innovations of index $\alpha \in (0, 2)$ (where $\operatorname{Var}(X_t) = \infty$, invalidating ordinary second-moment Yule–Walker and partial-correlation Granger tests), the causal $\mathrm{MA}(\infty)$ expansion $X_t = \sum_{k=0}^\infty \Psi_k \varepsilon_{t-k}$ still converges almost surely whenever $\sum_{k=0}^\infty \|\Psi_k\|^\delta < \infty$ for some $\delta < \min(1, \alpha)$.

## Depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)
- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Proof depends on

- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)
- [Probability integral transform](../../distributions/distribution-functions/copulas/map-cdf-eq-uniform.md)

## Sources

- J. Bodik, M. Paluš, and Z. Pawlas, *Causality in extremes of time series*, Extremes 27 (2024), 67–121, [DOI:10.1007/s10687-023-00479-5](https://doi.org/10.1007/s10687-023-00479-5), Section 1.2 (Eq. 3) and Section 2.
