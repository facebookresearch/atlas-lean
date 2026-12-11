# Identification of the exit-conditioned Brownian chaos measures

Let $D\subset\mathbb C$ be a bounded simply connected domain with boundary a finite union of analytic curves. Let $x_0\in D$ and $z\in\partial D$ be a point where the boundary is locally an analytic curve. Let $H_D(x,z)$ be the Poisson kernel, the density of the Brownian exit distribution with respect to arclength near $z$. Use the law $\mathbb P_D^{x_0,z}$ of Brownian motion from $x_0$ conditioned to exit at $z$, defined by the Doob transform with $H_D(\cdot,z)$. Set $0<\gamma<2$ and $a=\gamma^2/2$.

On the same stopped path, let $\mu^\gamma$ be Jego’s circle-local-time chaos under this conditional law, and let $\mathcal M_\infty^a$ be the partition-martingale limit of Aïdékon–Hu–Shi with thickness $a$ and endpoints $x_0,z$. Then $\mathbb P_D^{x_0,z}$-almost surely, as measures on $D$,

$$
\mu^\gamma(dx)=\sqrt{2\pi}\,\gamma\,\frac{H_D(x_0,z)}{H_D(x,z)}\,\mathcal M_\infty^a(dx).
$$

## Depends on

- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md)
- [Planar Dirichlet inner product and Green’s function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Exponential factorization of the Brownian thick-point mark law](jego-brownian-thick-point-factorization.md)
- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md)

## Expansion

State the exit-conditioned law, the partition-martingale construction and rooted identity (5.1) of Aïdékon–Hu–Shi. Record Jego’s same-path rooted excursion formula (6.3) and the exit conditioning in (6.2) and (6.5), including how to identify two random measures tested against the stopped path.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §1.2, Corollary 1.3, p. 6, and §6, (6.2), Proposition 6.2 and (6.3), pp. 32–33, and the proof of Corollary 1.3, (6.5), p. 34.
- É. Aïdékon, Y. Hu and Z. Shi, *Points of infinite multiplicity of planar Brownian motion: measures and local times*, Ann. Probab. 48 (2020), 1785–1825, <https://doi.org/10.1214/19-AOP1407>; locators in the [author version](https://arxiv.org/abs/1809.07094v1), §1.2, pp. 4–5, Notation 2.1, §4, (4.1) and Theorem 4.1, and §5, Proposition 5.1, (5.1).
