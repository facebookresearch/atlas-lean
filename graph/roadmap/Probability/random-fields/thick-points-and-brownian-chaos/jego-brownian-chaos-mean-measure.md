# Mean measure of subcritical Brownian multiplicative chaos

For $D\subset\mathbb C$ bounded, open and simply connected, a starting point $x_0\in D$, and $0<\gamma<2$, let $\mu^\gamma$ be the [subcritical Brownian chaos limit](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md). Write $R_D(x)$ for the conformal radius seen from $x$ and $G_D$ for the killed Brownian Green function with unit logarithmic singularity, in the convention of the linked first-moment estimates. For every Borel $A\subseteq D$,

$$
\mathbb E_{x_0}[\mu^\gamma(A)] = \sqrt{2\pi}\,\gamma \int_A R_D(x)^{\gamma^2/2}\,G_D(x_0,x)\,dx.
$$

The right-hand side is finite.

## Depends on

- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md)
- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md) (normalizations of $R_D$ and $G_D$)
- [Planar Dirichlet inner product and Green’s function](../gaussian-free-field/continuum-dirichlet-inner-product-and-green-function.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [First-moment estimates for the Brownian chaos cutoffs](jego-brownian-chaos-cutoff-first-moments.md)
- [Subcritical convergence of Brownian multiplicative chaos](jego-brownian-multiplicative-chaos-convergence-and-conformal-covariance.md) (fixed-set $L^1$ convergence)

## Expansion

Record the Green-function integrability bound for the total mass and the passage to the first moment on every Borel set under fixed-set $L^1$ convergence.

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, <https://doi.org/10.1214/19-AOP1399>; locators in the [author version](https://arxiv.org/abs/1812.01903v2), Theorem 1.2, (1.3), p. 3; (1.8)–(1.9), p. 8, normalization and local behavior; §2.2, proof of Lemma 2.2, pp. 9–10, conformal-radius and disk Green-function convention; §3, (3.3), p. 15, and §6, Proposition 6.1, pp. 31–32.
