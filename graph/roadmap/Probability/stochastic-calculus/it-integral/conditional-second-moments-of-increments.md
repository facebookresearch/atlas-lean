# Conditional second moments of the increments of a martingale with an angle bracket process

Let $(\Omega, \mathcal A, P)$ be a [probability space](../../foundations/probability-measures/is-probability-measure.md) with a [filtration](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t \ge 0}$, and let $M = (M_t)_{t \ge 0}$ be a real-valued [martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md) with respect to $(\mathcal F_t)$ and $P$ whose paths $t \mapsto M_t(\omega)$ are right-continuous, with [expectation](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E[M_t^2] < \infty$ for every $t \ge 0$. Let $\langle M\rangle$ be an [angle bracket process](angle-bracket-process.md) of $M$. Then for all $0 \le s \le t$, almost surely,

$$E\bigl[(M_t - M_s)^2 \mid \mathcal F_s\bigr] = E\bigl[M_t^2 - M_s^2 \mid \mathcal F_s\bigr] = E\bigl[\langle M\rangle_t - \langle M\rangle_s \mid \mathcal F_s\bigr],$$

with [conditional expectations](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) given $\mathcal F_s$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Angle bracket process of a square-integrable martingale](angle-bracket-process.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Taking out what is known](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Conditional expectation of a difference](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-sub.md)
- [Conditional expectation of a function measurable for the conditioning σ-algebra](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-of-strongly-measurable.md)
- [Every term of a martingale is integrable](../../martingales/martingales-submartingales-and-supermartingales/martingale-integrable.md)
- [The sum of two integrable functions is integrable](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md)
- [Integrability of a constant left multiple](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, <https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay> (file `IntroStochAnalysis2025.pdf`), Section 3.2, Assumption A and identity (3.16) (p. 34).
