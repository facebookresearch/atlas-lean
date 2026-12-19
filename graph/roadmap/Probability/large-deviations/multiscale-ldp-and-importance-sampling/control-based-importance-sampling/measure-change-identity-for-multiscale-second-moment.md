# Measure-change identity for the multiscale second moment

Fix $T > 0$, integers $d \ge 1$ and $m \ge 1$, $\varepsilon > 0$, $\delta > 0$, $t \in [0, T]$ and $x \in \mathbb{R}^d$. Consider the locally periodic multiscale small-noise diffusion with coefficients $b$, $c$, $\sigma$ satisfying the conditions for a unique strong solution, driven by an $\mathbb{R}^m$-valued [Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) $W$, with $\sigma(x, y)$ a $d \times m$ matrix. Let $h : \mathbb{R}^d \to \mathbb{R}$ be bounded and continuous, and let $\bar{u} : [t, T] \times \mathbb{R}^d \times \mathbb{T}^d \to \mathbb{R}^m$ be uniformly bounded and measurable. Let $X^\varepsilon$ be the original process started from $x$ at time $t$, and let $\bar{X}^\varepsilon$ solve $\bar{X}^\varepsilon(t) = x$ and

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

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)

## Expansion

- Define, for $\varepsilon,\delta>0$, functions $b,c:\mathbb R^d\times\mathbb R^d\to\mathbb R^d$ and a matrix-valued $\sigma$ on $\mathbb R^d\times\mathbb R^d$, all $\lambda$-periodic in the second variable, and a standard Brownian motion $W$, the locally periodic multiscale small-noise diffusion $X^\varepsilon$ on $[t,T]$ by $X^\varepsilon(t)=x$ and $dX^\varepsilon(s)=\bigl[\frac{\varepsilon}{\delta}b\bigl(X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)+c\bigl(X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)\bigr]ds+\sqrt\varepsilon\,\sigma\bigl(X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)dW(s)$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 3.1).
- Define, for the control $u(s)=\bar u\bigl(s,X^\varepsilon(s),X^\varepsilon(s)/\delta\bigr)$, the importance sampling measure $\bar{\mathrm P}^\varepsilon$ by $\frac{d\bar{\mathrm P}^\varepsilon}{d\mathrm P}=\exp\bigl\{-\frac{1}{2\varepsilon}\int_t^T\lVert u(s)\rVert^2ds+\frac{1}{\sqrt\varepsilon}\int_t^T\langle u(s),dW(s)\rangle\bigr\}$ (Dupuis, Spiliopoulos and Wang, 2011, arXiv:1107.5448v1, Section 4).

## Sources

- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Section 4, Lemma 4.3, [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
- Dupuis, Spiliopoulos and Wang, arXiv:1107.5448v1 (2011), read; published as the work cited above.
