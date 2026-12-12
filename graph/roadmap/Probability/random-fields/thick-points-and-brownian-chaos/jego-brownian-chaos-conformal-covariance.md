# Conformal covariance of subcritical Brownian multiplicative chaos

Let $D,D'\subset\mathbb C$ be bounded simply connected domains with boundaries that are finite unions of analytic curves, and let $\varphi:D\to D'$ be a conformal bijection. Fix $x_0\in D$ and $0<\gamma<2$, and let $\mu_{D,x_0}^\gamma$ and $\mu_{D',\varphi(x_0)}^\gamma$ be the [subcritical Brownian chaos measures](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md) for standard planar Brownian motion started at the indicated point and stopped on exiting its domain. Write $p=2+\gamma^2/2$.

As random measures on $D'$,

$$
\mu_{D',\varphi(x_0)}^\gamma\ \stackrel{\mathrm{law}}{=}\ \varphi_*\bigl(|\varphi'|^{p}\mu_{D,x_0}^\gamma\bigr).
$$

Here the right-hand measure of $A'\subseteq D'$ is $\int_{\varphi^{-1}(A')}|\varphi'(x)|^{p}\,\mu_{D,x_0}^\gamma(dx)$: the positive power weights the measure on the source before pushforward.

## Depends on

- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Identification of the exit-conditioned Brownian chaos measures](jego-exit-conditioned-chaos-identification.md)
- [Conformal invariance of the planar Dirichlet inner product and Green’s function](../gaussian-free-field/conformal-invariance-of-dirichlet-inner-product-and-green-function.md)

## Expansion

State the conformal transformation of the Aïdékon–Hu–Shi partition limit in Proposition 5.3, the transformation of the Poisson kernel at an analytic boundary point, and the disintegration of the unconditioned law over the exit point. The proof uses conformal covariance of a conditioned **limiting measure**, not an identity that a conformal map sends a circle to a circle.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), Corollary 1.4(iv), p. 6, and its proof in §6, (6.6), pp. 34–35, for the exit-disintegration argument; use the pushforward weight of Aïdékon–Hu–Shi Proposition 5.3 below for the direction of the derivative factor.
- É. Aïdékon, Y. Hu and Z. Shi, *Points of infinite multiplicity of planar Brownian motion: measures and local times*, Ann. Probab. 48 (2020), 1785–1825, <https://doi.org/10.1214/19-AOP1407>; locators in the [author version](https://arxiv.org/abs/1809.07094v1), Proposition 5.3, p. 39, gives the inverse weight on the target for the unweighted forward pushforward of the conditioned measure.
