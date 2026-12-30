# Zero time at a fixed level for a process with Gaussian increments from time zero

Let $(B_t)_{t\ge0}$ be a family of real random variables on a probability space $(\Omega,\mathcal F,\mathbb P)$ with continuous sample paths. For each $t>0$, suppose that $B_t-B_0$ is independent of $B_0$ and has the Gaussian law $\mathcal N(0,t)$ of mean zero and variance $t$. The distribution of $B_0$ is arbitrary.

Fix $a\in\mathbb R$. With probability one, for every finite $T\ge0$ the set of times in $[0,T]$ at which the process equals $a$ has Lebesgue measure zero:

$$
\int_0^T \mathbf 1_{\{B_s=a\}}\,ds=0.
$$

## Depends on

- [Gaussian (normal) distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [A real Gaussian law of positive variance gives every singleton mass zero](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-singletons.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)

## Sources

- The fixed-level result is derived here. The Gaussian and independence conventions are those of the linked definitions.
