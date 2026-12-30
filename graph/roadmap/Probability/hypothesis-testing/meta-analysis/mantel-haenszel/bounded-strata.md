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

- [Moments of the stratified cross-product contrast](contrast-moments.md)
- [First Borel–Cantelli lemma](../../../foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

Separate the fourth-moment estimate for bounded independent contrasts from almost sure control of the ratio.

## Sources

The linked summary odds ratio fixes the estimator and its zero-denominator convention. Strong consistency for this triangular array is derived here.
