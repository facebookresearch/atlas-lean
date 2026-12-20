# Jego's Brownian multiplicative chaos approximations

For planar Brownian motion killed upon exiting a bounded simply connected domain $D$, Jego's approximating Brownian multiplicative chaos measures exponentiate the square root of the rescaled circle local times $\sqrt{\varepsilon^{-1} L_{x,\varepsilon}(\tau)}$ with prefactor $\sqrt{|\log\varepsilon|}\,\varepsilon^{\gamma^2/2}$.

Let $D \subset \mathbb{R}^2$ be a bounded open simply connected planar domain, let $x_0 \in D$, and let $(B_t)_{t \ge 0}$ be a standard planar Brownian motion started at $x_0$ under $\mathbb{P}_{x_0}$, killed at its first exit time $\tau := \inf\{t \ge 0 : B_t \notin D\}$. Write $D(x,\varepsilon)$ for the open Euclidean disk centered at $x$ with radius $\varepsilon$. For $x\in D$ and $\varepsilon>0$ with $\partial D(x,\varepsilon)\subset D$, take $L_{x,\varepsilon}(\tau)$ to be the [jointly continuous version of the radial occupation local time](jego-circle-local-time-continuity.md) at level $\varepsilon$, with the $1/(2h)$ normalization of the annular occupation integral. Set $L_{x,\varepsilon}(\tau)=0$ when $\partial D(x,\varepsilon)\not\subset D$. In the formulas below $dx$ is planar Lebesgue area.

For every parameter $\gamma \in (0, 2)$ and $\varepsilon \in (0, 1)$, **Jego's approximating Brownian multiplicative chaos measure** $\mu_\varepsilon^\gamma$ on $D$ is defined for Borel sets $A \subseteq D$ by

$$
\mu_\varepsilon^\gamma(A) := \sqrt{|\log \varepsilon|}\,\varepsilon^{\gamma^2/2} \int_A \exp\!\left(\gamma \sqrt{\frac{1}{\varepsilon} L_{x,\varepsilon}(\tau)}\right) dx.
$$

Its companion **flat thick-point measure** $\nu_\varepsilon^\gamma$ on $D \times \mathbb{R}$ is defined for Borel $A \subseteq D$ and $T \subseteq \mathbb{R}$ by

$$
\nu_\varepsilon^\gamma(A \times T) := |\log \varepsilon|\,\varepsilon^{-\gamma^2/2} \int_A \mathbf{1}_{\left\{\sqrt{\frac{1}{\varepsilon} L_{x,\varepsilon}(\tau)} - \gamma \log(1/\varepsilon) \in T\right\}}\, dx.
$$

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Joint continuity of planar Brownian circle local times](jego-circle-local-time-continuity.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

None.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, [Project Euclid](https://doi.org/10.1214/19-AOP1399), [author version, arXiv:1812.01903v2](https://arxiv.org/abs/1812.01903v2), §1.1, occupation normalization and zero convention before (1.1), p. 2, Eqs. (1.1)–(1.2), p. 2, and Proposition 1.1, p. 4, for the joint version used in the definitions.
