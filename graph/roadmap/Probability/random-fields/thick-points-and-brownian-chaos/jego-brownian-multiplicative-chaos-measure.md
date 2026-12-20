# Jego's Brownian multiplicative chaos approximations

For planar Brownian motion killed upon exiting a bounded simply connected domain $D$, Jego's approximating Brownian multiplicative chaos measures exponentiate the square root of the rescaled circle local times $\sqrt{\varepsilon^{-1} L_{x,\varepsilon}(\tau)}$ with prefactor $\sqrt{|\log\varepsilon|}\,\varepsilon^{\gamma^2/2}$.

Let $D \subset \mathbb{R}^2$ be a bounded open simply connected planar domain, let $x_0 \in D$, and let $(B_t)_{t \ge 0}$ be a standard planar Brownian motion started at $x_0$ under $\mathbb{P}_{x_0}$, killed at its first exit time $\tau := \inf\{t \ge 0 : B_t \notin D\}$. For $x \in D$ and $\varepsilon > 0$ such that the circle $\partial D(x, \varepsilon)$ is contained in $D$, let $L_{x,\varepsilon}(\tau)$ denote the jointly continuous semimartingale local time at level $\varepsilon$ of the radial process $(|B_s - x|)_{0 \le s \le \tau}$:

$$
L_{x,\varepsilon}(\tau) := \lim_{r \downarrow 0} \frac{1}{2r} \int_0^\tau \mathbf{1}_{\{\varepsilon - r \le |B_s - x| \le \varepsilon + r\}}\, ds,
$$

with the convention $L_{x,\varepsilon}(\tau) := 0$ when $\partial D(x, \varepsilon) \not\subset D$.

For every parameter $\gamma \in (0, 2)$ and $\varepsilon \in (0, 1)$, **Jego's approximating Brownian multiplicative chaos measure** $\mu_\varepsilon^\gamma$ on $D$ is defined for Borel sets $A \subseteq D$ by

$$
\mu_\varepsilon^\gamma(A) := \sqrt{|\log \varepsilon|}\,\varepsilon^{\gamma^2/2} \int_A \exp\!\left(\gamma \sqrt{\frac{1}{\varepsilon} L_{x,\varepsilon}(\tau)}\right) dx.
$$

Its companion **flat thick-point measure** $\nu_\varepsilon^\gamma$ on $D \times \mathbb{R}$ is defined for Borel $A \subseteq D$ and $T \subseteq \mathbb{R}$ by

$$
\nu_\varepsilon^\gamma(A \times T) := |\log \varepsilon|\,\varepsilon^{-\gamma^2/2} \int_A \mathbf{1}_{\left\{\sqrt{\frac{1}{\varepsilon} L_{x,\varepsilon}(\tau)} - \gamma \log(1/\varepsilon) \in T\right\}}\, dx.
$$

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, [Project Euclid](https://doi.org/10.1214/19-AOP1399), Section 1.1, Equations (1.1) and (1.2).
