# Mantel–Haenszel summary odds ratio and test

In each stratum the first row of a $2\times 2$ table counts cases and the second counts noncases.
The first column records exposure and the second its absence. Omit strata with fewer than two people.
With margins fixed, the null of no association has odds ratio $1$ in every stratum. The alternative
considered here has the same population odds ratio $\psi\ne 1$ in every stratum, not necessarily
the same observed cross-product ratio.

The [summary odds ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio.md) pools cross-products. For positive denominator,
[agreement with one](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio-eq-one-iff.md) is equivalent to equality of observed
and null-expected totals of exposed cases. See also the [single-table identity](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/sub-expected-count.md)
and [recovery of a common observed ratio](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-odds-ratio-eq-of-common.md).

The test targets departures in a common direction. For observed minus expected total $S$ and
positive null variance $V$, the corrected statistic is $(|S|-1/2)^2/V$, distinct from the
[uncorrected statistic](../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/mantel-haenszel/summary-chi-square.md). The chi-square reference law is asymptotic.
The historical motivation is estimation of relative risk for rare disease in retrospective studies;
the estimator here targets an odds ratio, not an exact risk ratio.

- [Conditional law of the exposed-case count](conditional-law.md)
- [Joint case counts for a fixed exposure set](joint-case-counts-for-a-fixed-exposure-set.md)
- [Moments of the stratified cross-product contrast](contrast-moments.md)
- [Chi-square limit of the corrected Mantel–Haenszel test](corrected-test-limit.md)
- [Strong consistency with many bounded strata](bounded-strata.md)
- [Lower bound on the cross-product sum under interior margins](interior-margins-cross-product-sum-lower-bound.md)
- [Lower bound on the cross-product contrast under interior margins](cross-product-contrast-lower-bound-from-sum.md)
- [Finite-sample error of the Mantel–Haenszel summary odds ratio](finite-sample-error-of-the-summary-odds-ratio.md)
- [Consistency with a fixed number of growing strata](consistency-for-growing-strata.md)

## Sources

- N. Mantel and W. Haenszel, *Statistical aspects of the analysis of data from retrospective studies of disease*, J. Natl. Cancer Inst. 22 (1959), 719–748, pp. 734–736, for the historical test and summary estimate (not read; unverified). <https://doi.org/10.1093/jnci/22.4.719>
