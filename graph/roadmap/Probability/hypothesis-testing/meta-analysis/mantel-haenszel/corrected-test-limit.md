# Chi-square limit of the corrected Mantel–Haenszel test

For each $n\ge 1$, take $n$ independent fixed-margin tables under the [conditional null law](conditional-law.md)
with $\psi=1$, all rows of this triangular array defined on a common probability space.
Within each row suppress $n$ in the notation: $T_i\ge 2$ is the table size, $N_i,M_i$ are the fixed
case and exposure counts in $\{0,\ldots,T_i\}$, and $A_i$ counts exposed cases. Put

$$S_n=\sum_{i=1}^n\left(A_i-\frac{N_i M_i}{T_i}\right),\qquad
V_n=\sum_{i=1}^n\frac{N_i(T_i-N_i)M_i(T_i-M_i)}{T_i^2(T_i-1)}.$$

Suppose $V_n>0$, $V_n\to\infty$ and $\max_{i\le n}T_i/\sqrt{V_n}\to 0$.
Then the continuity-corrected statistic converges in distribution as $n\to\infty$:

$$\frac{(|S_n|-1/2)^2}{V_n}\ \longrightarrow\ \chi^2_1.$$

There is no truncation at zero before squaring. No independence between rows is required.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Fixed-margin null expectation](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/expected-count.md)
- [Fixed-margin null variance](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/count-variance.md)
- [Chi-square law](../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Moments of the stratified cross-product contrast](contrast-moments.md)
- [Lindeberg condition](../../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-condition-triangular.md)
- [Lindeberg–Feller theorem](../../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Continuous mapping theorem](../../../convergence-of-measures/continuous-mapping-theorem/continuous-mapping.md)
- [Square of a standard normal variable](../../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/gaussian-real-map-sq.md)

## Expansion

Separate the array central limit theorem for the standardized contrast from the effect of the continuity correction.

## Sources

The correction is the convention in the [topic overview](README.md). The limit under these size conditions is derived here.
