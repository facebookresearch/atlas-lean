# Expected occupation of thin bands and simultaneous finite time horizons

Let $(B_t)_{t\ge 0}$ be a family of real random variables on a probability space
$(\Omega,\mathcal F,\mathbb P)$ with continuous sample paths. For each $t>0$,
suppose $B_t-B_0$ is independent of $B_0$ and has the Gaussian law $\mathcal N(0,t)$
of mean zero and variance $t$. The initial law is arbitrary. Increments at
different times need not be independent.

Fix $a\in\mathbb R$. For all finite $T,h\ge 0$, the expected time spent within
$h$ of $a$ satisfies

$$
\mathbb E\left[\int_0^T \mathbf 1_{\{|B_s-a|\le h\}}\,ds\right]
\le 4h\sqrt{\frac{T}{2\pi}}.
$$

Time is measured by Lebesgue measure. At $T=0$ the occupation time is zero on
every path, even if $B_0=a$. For the fixed level $a$, there is a single event
of probability one on which

$$
\int_0^T \mathbf 1_{\{B_s=a\}}\,ds=0
\qquad\text{for every finite }T\ge 0.
$$

The exceptional set may depend on $a$.

## Depends on

- [Gaussian distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [A uniform spatial small-interval bound after a Gaussian increment](a-uniform-spatial-small-interval-bound-after-a-gaussian-increment.md)
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md) for the jointly measurable indicator
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Countable conjunction commutes with almost everywhere](../../bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md) for the integer horizons

## Expansion

Use `MeasureTheory.measurable_uncurry_of_continuous_of_measurable` for joint
measurability. Separate the positive-time estimate from the passage to one
event for all finite horizons at the fixed level.

## Sources

- The occupation bound and fixed-level result are derived here. The linked Gaussian and independence definitions supply only the conventions (not read; unverified).
