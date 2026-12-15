# Itô isometry for elementary integrands against a martingale with an angle bracket process

Let $(\Omega, \mathcal A, P)$ be a [probability space](../../foundations/probability-measures/is-probability-measure.md) with a [filtration](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t \ge 0}$, and let $M = (M_t)_{t \ge 0}$ be a real-valued [martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md) with respect to $(\mathcal F_t)$ and $P$ whose paths $t \mapsto M_t(\omega)$ are right-continuous, with [expectation](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md) $E[M_t^2] < \infty$ for every $t \ge 0$. Let $\langle M\rangle$ be an [angle bracket process](angle-bracket-process.md) of $M$, and for each $\omega$ write $\langle M\rangle(\omega, ds)$ for the [Stieltjes measure](../../../MeasureTheory/measures/lebesgue-stieltjes-measures/stieltjes-measure.md) of the continuous non-decreasing function $t \mapsto \langle M\rangle_t(\omega)$ on $[0, \infty)$.

Let $H$ be an [elementary integrand](elementary-integrand.md) for $(\mathcal F_t)$ whose times are strictly increasing, $0 \le t_0 < t_1 < \dots < t_n$ with $n \ge 1$, and whose coefficients $A_0, \dots, A_{n-1}$ are bounded random variables with each $A_i$ measurable with respect to $\mathcal F_{t_i}$, with [process](to-process.md) $H_s = \sum_{i=0}^{n-1} A_i \mathbf 1_{(t_i, t_{i+1}]}(s)$. Let $\int_0^u H_s \, dM_s = \sum_{i=0}^{n-1} A_i (M_{t_{i+1} \wedge u} - M_{t_i \wedge u})$ be its [elementary Itô integral](ito-integral.md) against $M$. Then for every $u \ge 0$,

$$E\Bigl[\Bigl(\int_0^u H_s \, dM_s\Bigr)^2\Bigr] = E\Bigl[\int_{(0, u)} H_s^2 \, \langle M\rangle(ds)\Bigr],$$

where, for each $\omega$, the inner integral on the right is the [integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md) of the nonnegative function $s \mapsto H_s(\omega)^2$ over the open interval $(0, u)$ against $\langle M\rangle(\omega, ds)$, and both sides are integrals of nonnegative functions with values in $[0, \infty]$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Angle bracket process of a square-integrable martingale](angle-bracket-process.md)
- [Stieltjes measure of a non-decreasing right-continuous function](../../../MeasureTheory/measures/lebesgue-stieltjes-measures/stieltjes-measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Elementary integrand](elementary-integrand.md)
- [Elementary integrand as a process](to-process.md)
- [Itô integral of an elementary integrand](ito-integral.md)

## Proof depends on

- [Conditional second moments of the increments of a martingale with an angle bracket process](conditional-second-moments-of-increments.md)
- [Taking out what is known](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Conditional expectation of a difference](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-sub.md)
- [Conditional expectation of a function measurable for the conditioning σ-algebra](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-of-strongly-measurable.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Every term of a martingale is integrable](../../martingales/martingales-submartingales-and-supermartingales/martingale-integrable.md)
- [The sum of two integrable functions is integrable](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md)
- [Integrability of a constant left multiple](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)
- [Integrability of a finite pointwise sum](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-finset-sum.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Hölder's inequality with an essentially bounded factor](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Partition intervals of an elementary integrand are disjoint](disjoint-ioc-time.md)
- [Elementary integrand on a partition interval](to-process-eq-of-mem.md)
- [Additivity of the integral when one function is measurable](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Stieltjes measure of a half-open interval](../../../MeasureTheory/measures/lebesgue-stieltjes-measures/stieltjes-measure-ioc.md)
- [Stieltjes measure of an open interval](../../../MeasureTheory/measures/lebesgue-stieltjes-measures/stieltjes-measure-ioo.md)
- [Left limit of a function continuous from the left](../../../Topology/ordered-topological-spaces/one-sided-neighbourhoods-limits-and-continuity/left-lim-eq-of-continuous-within.md)

## Sources

- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, <https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay> (file `IntroStochAnalysis2025.pdf`), Section 3.2, Assumption A and the measures $\langle M\rangle(\omega, dt)$ (p. 34), and Theorem 3.7 with its proof (pp. 34–35), whose proof uses the notation of the proof of Theorem 3.6 (p. 33).
