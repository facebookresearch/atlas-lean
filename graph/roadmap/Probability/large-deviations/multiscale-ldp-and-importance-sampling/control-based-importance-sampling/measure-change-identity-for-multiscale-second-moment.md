# Measure-change identity for the multiscale second moment

Fix $T > 0$, integers $d \ge 1$ and $m \ge 1$, $\varepsilon > 0$, $\delta > 0$, $t \in [0, T]$ and $x \in \mathbb{R}^d$. Consider the [locally periodic multiscale small-noise diffusion](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md) with coefficients $b$, $c$, $\sigma$ satisfying the conditions for a unique strong solution, driven by an $\mathbb{R}^m$-valued [Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) $W$, with $\sigma(x, y)$ a $d \times m$ matrix. Let $h : \mathbb{R}^d \to \mathbb{R}$ be bounded and continuous, and let $\bar{u} : [t, T] \times \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^m$ be uniformly bounded and measurable. Let $X^\varepsilon$ be the original process started from $x$ at time $t$, and let $\bar{X}^\varepsilon$ solve $\bar{X}^\varepsilon(t) = x$ and

$$
d\bar{X}^\varepsilon(s) = \left[\frac{\varepsilon}{\delta}b + c\right](\bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta) ds + \sigma(\bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta)\left[\sqrt{\varepsilon} dW(s) - \bar{u}(s, \bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta) ds\right]
$$

for $s \in [t, T]$. Let $\mathrm{P}$ be the original measure with expectation $\mathbb{E}$, let $\bar{\mathrm{P}}^\varepsilon$ be the importance sampling measure induced by $\bar{u}$ with expectation $\bar{\mathbb{E}}^\varepsilon$, and define

$$
Q^\varepsilon(t, x; \bar{u}) := \bar{\mathbb{E}}^\varepsilon\left[\exp(-2h(X^\varepsilon(T))/\varepsilon) \left(\frac{d\mathrm{P}}{d\bar{\mathrm{P}}^\varepsilon}(X^\varepsilon)\right)^2\right].
$$

Then

$$
Q^\varepsilon(t, x; \bar{u}) = \mathbb{E}\left[\exp(-2h(\bar{X}^\varepsilon(T))/\varepsilon + \frac{1}{\varepsilon}\int_t^T \Vert \bar{u}(s, \bar{X}^\varepsilon(s), \bar{X}^\varepsilon(s)/\delta) \Vert^2 ds)\right].
$$

## Depends on

- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Performance guarantee and asymptotic optimality of subsolution importance sampling](asymptotic-optimality-of-subsolution-importance-sampling.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](../multiscale-and-interacting-particle-ldp/dupuis-spiliopoulos-multiscale-ldp.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 4, Lemma 4.3, [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
