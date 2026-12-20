# Non-Gaussian-multiplicative-chaos property of the Critical 2D SHF

Although the Critical 2D Stochastic Heat Flow $\mathscr{Z}^\vartheta_t(dx)$ is a singular random measure whose two-point covariance diverges like $\log|x - y|^{-1}$ (matching a log-log-correlated GMC), it is strictly not a Gaussian multiplicative chaos: its third and higher moments strictly exceed those of the matched GMC.

Let $\mathscr{Z}^\vartheta_t(dx) := \int_{\mathbb{R}^2} \mathscr{Z}^\vartheta_{0, t}(dx, dy)$ be the spatial marginal of the Critical 2D Stochastic Heat Flow started from flat initial data at time $t > 0$ and parameter $\vartheta \in \mathbb{R}$. Its two-point covariance kernel diverges logarithmically as $\log |x - y|^{-1}$ as $|x - y| \downarrow 0$ (Eq. (1.11)), matching the covariance of a **Gaussian multiplicative chaos** $\mathscr{M}(dx)$ built from a log-log-correlated Gaussian field (whose exponential covariance is $\log|x - y|^{-1}$) with the same first two moments as $\mathscr{Z}^\vartheta_t(dx)$.

**Theorem (Caravenna–Sun–Zygouras non-GMC theorem).** For every $\vartheta \in \mathbb{R}$ and $t > 0$:

1. *(Non-GMC law, Theorem 1.2.)* The random measure $\mathscr{Z}^\vartheta_t(dx)$ is **not** a Gaussian multiplicative chaos (i.e., its law does not coincide with $\mathscr{M}(dx)$ for any centered Gaussian field).
2. *(Strict third- and higher-moment excess, Theorems 1.3 and 1.5.)* For every test function $\varphi$ that is a ball indicator, a 2D heat kernel, or a radially decreasing function satisfying Eq. (4.11) of CSZ (2023), the third moment strictly exceeds that of the matched GMC $\mathscr{M}$:

$$
\mathbb{E}\bigl[\mathscr{Z}^\vartheta_t(\varphi)^3\bigr] > \mathbb{E}\bigl[\mathscr{M}(\varphi)^3\bigr];
$$

moreover (Theorem 1.5, Eq. (1.14)–(1.15)), there exists a constant $\eta = \eta_{t, \vartheta} > 0$ uniform in $h \ge 3$ such that $\mathbb{E}\bigl[(2\mathscr{Z}^\vartheta_t(g_\delta))^h\bigr] \ge (1 + \eta)\, \mathbb{E}\bigl[(2\mathscr{Z}^\vartheta_t(g_\delta))^2\bigr]^{\binom{h}{2}}$ for all $\delta \in (0, 1)$ and asymptotically $\liminf_{\delta \downarrow 0} \mathbb{E}[\mathscr{Z}^\vartheta_t(g_\delta)^h] / \mathbb{E}[\mathscr{M}(g_\delta)^h] \ge 1 + \eta$.

## Depends on

- [Caravenna–Sun–Zygouras Critical 2D Stochastic Heat Flow](critical-2d-stochastic-heat-flow-limit.md)

## Proof depends on

- [Caravenna–Sun–Zygouras Critical 2D Stochastic Heat Flow](critical-2d-stochastic-heat-flow-limit.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d stochastic heat flow is not a Gaussian multiplicative chaos*, Ann. Probab. 51 (2023), 2265–2300, Theorem 1.2, Theorem 1.3, and Theorem 1.5, [Project Euclid](https://doi.org/10.1214/23-aop1648).
