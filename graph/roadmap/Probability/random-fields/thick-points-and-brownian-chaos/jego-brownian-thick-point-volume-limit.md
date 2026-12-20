# Rescaled volume of Brownian circle thick points

Let $D\subset\mathbb C$ be bounded, open and simply connected, and let standard planar Brownian motion start at $x_0\in D$ and stop at its first exit time $\tau$. For $0<\gamma<2$, let $\mu^\gamma$ be its [Brownian chaos limit](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md). For $0<\varepsilon<1$ use the circle local time in Jego’s normalization, and put

$$
T_\varepsilon^\gamma=\left\{x\in D:L_{x,\varepsilon}(\tau)\ge\gamma^2\varepsilon(\log\varepsilon)^2\right\}.
$$

Then, with $\operatorname{Leb}$ denoting planar Lebesgue measure,

$$
|\log\varepsilon|\,\varepsilon^{-\gamma^2/2}\operatorname{Leb}(T_\varepsilon^\gamma)
\xrightarrow[\varepsilon\downarrow0]{L^1(\mathbb P_{x_0})}
\frac{\mu^\gamma(D)}{\sqrt{2\pi}\,\gamma}.
$$

The sets at positive radius use the local time of a circle; they are not the disk-occupation thick-point sets defined by a limit over radii.

## Depends on

- [Jego’s Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md) (fixed-set upper-tail convergence)
- [Exponential factorization of the Brownian thick-point mark law](jego-brownian-thick-point-factorization.md)

## Expansion

Record how the finite-radius threshold with $\ge$ is matched with the open upper tail used in Proposition 6.1, (6.1). For the total mass, use the fixed-set estimate at $A=D$, not just vague convergence.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §1.1, (1.4) and Corollary 1.1, p. 4, and §6, Proposition 6.1, (6.1), pp. 31–32.
