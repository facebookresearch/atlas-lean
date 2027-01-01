# A uniform spatial small-interval bound after a Gaussian increment

Let $B_0$ and $B_t$ be real random variables on a probability space
$(\Omega,\mathcal F,\mathbb P)$, where $t>0$. Suppose that $B_t-B_0$ is independent
of $B_0$ and has the Gaussian law $\mathcal N(0,t)$ of mean zero and variance $t$.
The law of $B_0$ is arbitrary.

For every bounded interval $J$ and, more generally, every Borel set $J\subseteq\mathbb R$
of finite Lebesgue measure $|J|$,

$$
\mathbb P(B_t\in J)\le \frac{|J|}{\sqrt{2\pi t}}.
$$

In particular, $B_t$ gives every singleton probability zero. This conclusion need
not hold at time zero: $B_0$ may be constant.

## Depends on

- [Gaussian distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Joint law of a finite independent family](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Product measure by vertical sections](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Translation invariance of Lebesgue measure](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/translation-invariance-of-lebesgue-measure/lebesgue-translation-invariance.md)
- [Gaussian singletons have mass zero at positive variance](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-singletons.md) for the singleton case

## Expansion

Separate the uniform estimate for translates of $J$ under the Gaussian law
from averaging over the initial distribution.

## Sources

- The bound is derived here. The linked Gaussian and independence definitions supply only the conventions (not read; unverified).
