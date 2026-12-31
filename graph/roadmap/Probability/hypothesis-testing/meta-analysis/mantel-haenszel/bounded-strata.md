# Strong consistency with many bounded strata

For each $n\ge 1$, consider $n$ independent tables under the [conditional law](conditional-law.md)
with a common odds ratio $\psi>0$ fixed across all rows and strata. Take all rows on a common
probability space with arbitrary dependence between rows. Within a row, let $A_i,B_i$ denote exposed
and unexposed cases, $C_i,D_i$ exposed and unexposed noncases and $T_i$ the table total.
Assume $2\le T_i\le L$ for a fixed integer $L$ and that both row totals and both column totals
of every table are fixed and strictly positive. Put

$$P_n=\sum_{i=1}^n A_iD_i/T_i,\qquad Q_n=\sum_{i=1}^n B_iC_i/T_i.$$

Then almost surely $Q_n>0$ for all sufficiently large $n$ and the summary odds ratio
$R_n=P_n/Q_n$ converges to $\psi$ as $n\to\infty$, with $R_n=0$ when $Q_n=0$.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Mantel–Haenszel summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md)

## Proof depends on

- [Moments of the stratified cross-product contrast](contrast-moments.md): each contrast $F_i$ has mean $0$.
- [Strong law for bounded row-independent triangular arrays](../../../laws-of-large-numbers/strong-law-of-large-numbers/bounded-row-independent-triangular-arrays.md): applied to the contrasts and to centred indicators.
- [Conditional law of the exposed-case count](conditional-law.md) and [the extended hypergeometric distribution](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/extended-hypergeometric/ext-hypergeom.md): every value of $A_i$ in the support interval has positive probability.
- [Composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md): $Y_i$ and $J_i$ are measurable functions of the table.
- [Expectation of a sum of indicators](../../../laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md): the expectation of an indicator is the probability of its event.
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): linearity of expectation, with constant factors (Mathlib, `MeasureTheory.integral_const_mul`).
- [Measurable functions of independent random variables are independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md): functions of independent variables are independent.
- A function on a nonempty finite set attains its minimum (Mathlib, `Set.exists_min_image`), so a minimum of finitely many positive numbers is positive; there are finitely many margin triples with $T\le L$ (plain text).

## Expansion

- Formalize the strong consistency of the Mantel–Haenszel odds ratio with many bounded strata.

## Sources

The linked summary odds ratio fixes the estimator and its zero-denominator convention. Strong consistency for this triangular array is derived here.
