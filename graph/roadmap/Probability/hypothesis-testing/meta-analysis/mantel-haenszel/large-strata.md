# Consistency with a fixed number of growing strata

For each $n\ge 1$, take a fixed number $K\ge 1$ of independent tables under the
[conditional law](conditional-law.md) with the same odds ratio $\psi>0$ for all $n$ and strata.
Suppress $n$ on individual counts. In stratum $i$, $A_i,B_i$ count exposed and unexposed cases,
$C_i,D_i$ exposed and unexposed noncases, and the fixed total $T_i\ge 2$ tends to infinity with $n$.
For a fixed $0<\delta\le 1/2$, require each of the four fixed margins (two row and two column totals)
to be at least $\delta T_i$. Write

$$H_n=\sum_{i=1}^K T_i,\quad P_n=\sum_{i=1}^K A_iD_i/T_i,\quad
Q_n=\sum_{i=1}^K B_iC_i/T_i,\quad R_n=P_n/Q_n,$$

with $R_n=0$ if $Q_n=0$. For every $\varepsilon>0$ put

$$b=\frac{\delta^2\varepsilon}{4(1+\psi+\varepsilon)}.$$

Then for every $n$,

$$\Pr\big(Q_n=0\ \text{or}\ |R_n-\psi|\ge\varepsilon\big)
\le \frac{\psi\max(1,\psi)}{b^2 H_n}.$$

In particular, the probability of a zero denominator tends to zero and $R_n$ converges in probability to $\psi$.

## Depends on

- [Conditional law of the exposed-case count](conditional-law.md)
- [Mantel–Haenszel summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md)

## Proof depends on

- [Moments of the stratified cross-product contrast](contrast-moments.md)
- [Chebyshev’s inequality](../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Expansion

Separate the deterministic bound from interior margins, the finite-sample error estimate and the probability limit.

## Sources

The linked summary odds ratio fixes the estimator and its zero-denominator convention. The quantitative bound and consistency result are derived here.
