# Thick-point carrier of subcritical Brownian multiplicative chaos

Let $D\subset\mathbb C$ be bounded and simply connected, with boundary a finite union of analytic curves. Let standard planar Brownian motion start at $x_0\in D$ and stop at its first exit $\tau$ from $D$. Let $\mu^\gamma$ be its [subcritical Brownian chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md) for $0<\gamma<2$ and put $a=\gamma^2/2$.

For $x\in D$ and $r>0$, let $N_r^x$ count excursions away from $x$ that reach the circle of radius $r$ centered at $x$ before $\tau$, in the convention of (1.5). The two exact-thickness sets are

$$
A_a=\left\{x\in D:\lim_{r\downarrow0}\frac{N_r^x}{\log(1/r)}=a\right\},\qquad
T_a=\left\{x\in D:\lim_{r\downarrow0}\frac{\int_0^\tau \mathbf 1_{\{|B_s-x|<r\}}\,ds}{r^2(\log(1/r))^2}=a\right\}.
$$

Almost surely $\mu^\gamma(D)>0$ and $\mu^\gamma$ is carried by both $A_a$ and $T_a$, meaning that their complements in $D$ have zero $\mu^\gamma$ mass. Its carrying dimension, the infimum of the Hausdorff dimensions of Borel sets carrying it, is $2-a$. Here the Hausdorff dimension of a set is the infimum of the exponents $s\ge0$ for which its $s$-dimensional Hausdorff measure vanishes.

## Depends on

- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md)
- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Identification of the exit-conditioned Brownian chaos measures](jego-exit-conditioned-chaos-identification.md)

## Expansion

State the positive-mass, carrier and carrying-dimension results for the Aïdékon–Hu–Shi partition limit. Record disintegration of the original Brownian law over its exit location, as in the proof of Corollary 1.4(i)–(iii). The Hausdorff dimension of the whole disk-occupation thick-point set does not by itself give the chaos measure’s carrying dimension.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), §1.2, (1.5)–(1.6), pp. 4–5, Corollary 1.4(i)–(iii), pp. 6–7, and its proof in §6, p. 34.
- É. Aïdékon, Y. Hu and Z. Shi, *Points of infinite multiplicity of planar Brownian motion: measures and local times*, Ann. Probab. 48 (2020), 1785–1825, <https://doi.org/10.1214/19-AOP1407>; locators in the [author version](https://arxiv.org/abs/1809.07094v1), (1.1)–(1.3), Theorem 1.1, pp. 2–3, and Proposition 5.4, p. 39.
