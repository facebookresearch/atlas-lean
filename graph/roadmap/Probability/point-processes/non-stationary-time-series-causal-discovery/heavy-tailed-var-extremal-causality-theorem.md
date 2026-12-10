# Extremal causal identifiability and minimal delay in heavy-tailed VAR(q) processes

In a stable heavy-tailed bivariate $\mathrm{VAR}(q)$ process with nonnegative lag coefficients and i.i.d. regularly varying innovations of common tail index $\theta > 0$, $\mathbf{X} \to \mathbf{Y}$ implies $\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p) = 1$ for $p \ge s$ (the minimal delay) while $\Gamma^{\mathrm{time}}_{\mathbf{Y} \to \mathbf{X}}(p) < 1$ for all $p \ge 1$, even under a common cause.

Let $(\mathbf{X}, \mathbf{Y}) = ((X_t, Y_t))_{t \in \mathbb{Z}}$ follow a stable heavy-tailed bivariate $\mathrm{VAR}(q)$ model ($\mathrm{hVAR}(q, \theta)$) with nonnegative lag coefficients and i.i.d. regularly varying innovations $\varepsilon_t^X, \varepsilon_t^Y \sim \mathrm{RV}(\theta)$ of common tail index $\theta > 0$ (and negligible lower tails):

$$
X_t = \sum_{i=1}^q \alpha_i X_{t-i} + \sum_{i=1}^q \beta_i Y_{t-i} + \varepsilon_t^X, \qquad Y_t = \sum_{i=1}^q \gamma_i X_{t-i} + \sum_{i=1}^q \delta_i Y_{t-i} + \varepsilon_t^Y,
$$

with $\alpha_i, \beta_i, \gamma_i, \delta_i \ge 0$. Suppose $\mathbf{X}$ causes $\mathbf{Y}$ ($\gamma_r > 0$ for at least one $r \in \{1, \dots, q\}$) and $\mathbf{Y}$ does not cause $\mathbf{X}$ ($\beta_1 = \dots = \beta_q = 0$), and define the **minimal delay** $s = \min\{r \in \{1, \dots, q\} : \gamma_r > 0\}$.

1. **Directional asymmetry and minimal delay (Theorem 1 and Lemma 2).** For every integer horizon $p \ge s$ (in particular for $p = q$),

$$
\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(p) = 1 \qquad \text{and} \qquad \Gamma^{\mathrm{time}}_{\mathbf{Y} \to \mathbf{X}}(p) < 1,
$$

whereas $\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(r) < 1$ for every $0 \le r < s$, identifying both the causal direction $\mathbf{X} \to \mathbf{Y}$ and the minimal lag $s$.

2. **Real-valued coefficients under the extremal causal condition (Theorem 3).** Allowing possibly negative lag coefficients with two-sided regularly varying innovations $|\varepsilon_t^X|, |\varepsilon_t^Y| \sim \mathrm{RV}(\theta)$ of full support on $\mathbb{R}$, if the $\mathrm{MA}(\infty)$ expansion $X_t = \sum_{i=0}^\infty a_i \varepsilon_{t-i}^X$, $Y_t = \sum_{i=0}^\infty b_i \varepsilon_{t-i}^Y + \sum_{i=0}^\infty d_i \varepsilon_{t-i}^X$ satisfies the **extremal causal condition** ($\exists r \le q$ such that $a_i \ne 0 \implies d_{i+r} \ne 0$ for all $i \ge 0$), then $\Gamma^{\mathrm{time}}_{|\mathbf{X}| \to |\mathbf{Y}|}(q) = 1$ while $\Gamma^{\mathrm{time}}_{|\mathbf{Y}| \to |\mathbf{X}|}(q) < 1$.

3. **Robustness to common causes (Theorem 4).** In a three-dimensional stable $\mathrm{hVAR}(q, \theta)$ system $(\mathbf{X}, \mathbf{Y}, \mathbf{Z})$ where $\mathbf{Z}$ is a (possibly unobserved) common cause of $\mathbf{X}$ and $\mathbf{Y}$ with innovation tail index at least $\theta$ and neither $\mathbf{X}$ nor $\mathbf{Y}$ causes $\mathbf{Z}$, if $\mathbf{Y}$ does not cause $\mathbf{X}$ then $\Gamma^{\mathrm{time}}_{\mathbf{Y} \to \mathbf{X}}(p) < 1$ for every $p \in \mathbb{N}$.

## Depends on

- [Causal tail coefficient for heavy-tailed time series](extremal-time-series-causality-and-lag-identification.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)

## Proof depends on

- [Causal tail coefficient for heavy-tailed time series](extremal-time-series-causality-and-lag-identification.md)
- [Regularly varying function](../../infinite-divisibility-regular-variation/regular-variation/is-regularly-varying.md)

## Expansion

Break down into four self-contained sub-results following Bodik, Paluš, and Pawlas (2024), Sections 2–3 and Appendices A–B:

1. **Infinite moving-average tail equivalence:** establish single-big-jump tail asymptotics for the convergent $\mathrm{MA}(\infty)$ linear combinations $X_t = \sum_{i=0}^\infty a_i \varepsilon_{t-i}^X$ and $Y_t = \sum_{i=0}^\infty b_i \varepsilon_{t-i}^Y + \sum_{i=0}^\infty d_i \varepsilon_{t-i}^X$ under $\varepsilon_t \sim \mathrm{RV}(\theta)$ (Proposition 2 and Appendix A).
2. **Forward unit limit and minimal delay (Theorem 1 and Lemma 2):** prove that under $\gamma_s > 0$ and nonnegative coefficients, $a_i > 0 \implies d_{i+s} > 0$ for all $i \ge 0$ (Lemma 1), forcing $F_Y(Y_s) \to 1$ in probability on $\{F_X(X_0) > u\}$ as $u \to 1^-$, while $\Gamma^{\mathrm{time}}_{\mathbf{X} \to \mathbf{Y}}(r) < 1$ for $r < s$.
3. **Strict reverse bound $< 1$ and common-cause extension (Theorems 1 and 4):** show that the strictly positive tail mass contributed by $\varepsilon_0^Y$ to $Y_0$ leaves $(X_0, \dots, X_p)$ independent of $\varepsilon_0^Y$ with $\mathbb{E}[\max\{F_X(X_0), \dots, F_X(X_p)\}] < 1$, yielding $\Gamma^{\mathrm{time}}_{\mathbf{Y} \to \mathbf{X}}(p) < 1$ even with a common cause $\mathbf{Z}$ of tail index $\ge \theta$.
4. **Signed-coefficient extension (Theorem 3):** apply the extremal causal condition to $|\mathbf{X}|$ and $|\mathbf{Y}|$ under full-support two-sided regularly varying innovations.

## Sources

- J. Bodik, M. Paluš, and Z. Pawlas, *Causality in extremes of time series*, Extremes 27 (2024), 67–121, [DOI:10.1007/s10687-023-00479-5](https://doi.org/10.1007/s10687-023-00479-5), Section 2 (Theorem 1) and Section 3 (Definition 5, Lemma 1, Theorem 3, Theorem 4, Definition 6, Lemma 2).
