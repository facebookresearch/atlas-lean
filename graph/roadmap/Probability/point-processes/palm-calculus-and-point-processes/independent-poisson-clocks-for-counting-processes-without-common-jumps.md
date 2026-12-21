# Independent Poisson clocks for counting processes without common jumps

Let $R_1,\ldots,R_m$, $m\ge 1$, be counting processes adapted to the same filtration $(\mathcal F_t)_{t\ge 0}$ on a probability space. Suppose that no two coordinates jump at the same time. For each $i$, let $\lambda_i$ be a nonnegative adapted intensity of $R_i$ for this filtration, in the sense of the martingales stopped at the successive jumps of the vector $R=(R_1,\ldots,R_m)$.

There exist mutually independent Poisson processes $Y_1,\ldots,Y_m$ of rate one, on an enlargement of the probability space if necessary, such that

$$
R_i(t)=Y_i\!\left(\int_0^t\lambda_i(s)\,ds\right),\qquad 1\le i\le m,\quad t\ge 0.
$$

The identities hold as processes, almost surely. On an enlargement the original counts and intensities are read through the projection to the original space, which preserves its probability measure. Independence concerns the drivers $Y_i$ as random paths with the coordinate σ-algebra.

## Depends on

- [Intensity in a finite system of counting processes](intensity-in-a-finite-system-of-counting-processes.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Poisson process](../poisson-processes/is-poisson-process.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

None.

## Sources

- D. F. Anderson and T. G. Kurtz, [*Continuous time Markov chain models for chemical reaction networks*](https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf), authors’ copy, Chapter 1, §2.3, Lemma 1.4 and the intensity definition immediately before it; §2.1, (2.1) and the following sentence for the unit rate.
