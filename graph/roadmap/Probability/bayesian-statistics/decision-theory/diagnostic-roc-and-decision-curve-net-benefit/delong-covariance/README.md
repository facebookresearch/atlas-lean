# DeLong nonparametric covariance for correlated ROC areas

Suppose the same two diagnostic markers are measured on every subject in two independent case and control samples, with subjects i.i.d. within each cohort. Let $n_1,n_0$ tend to infinity with $n_1/(n_1+n_0)$ tending to an interior proportion. For every fixed coefficient vector $c$, the DeLong estimate of the variance of the contrast $c^\mathsf T\widehat\theta$ of the two empirical ROC areas, multiplied by $n_1+n_0$, converges in probability to the variance of the normal limit of $\sqrt{n_1+n_0}\,c^\mathsf T(\widehat\theta-\theta)$. Ties in a case–control comparison count as one half.

## Idea

Average the paired score comparisons once over controls for each case and once over cases for each control. The two sets of placement vectors keep the dependence between marker scores measured on the same subject. Their within-cohort covariance matrices, divided by the two cohort sizes, supply the two terms of the estimator. For comparison of the areas, the variance of their difference is the relevant quantity, rather than either marginal variance alone.

The [empirical AUC identity](../../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md) is applied to each marker. This is a two-sample setting, distinct from the [one-sample U-statistic](../../../../nonparametric-survival/u-statistics/u-statistic.md) and its [Hoeffding variance formula](../../../../nonparametric-survival/u-statistics/variance-u-statistic.md).

## Statements

- [Consistency of the scaled DeLong covariance estimator](delong-scaled-covariance-consistency.md)
- [Population projection components of paired ROC areas](paired-auc-projection-components.md)
- [DeLong estimator from case and control placement vectors](delong-structural-components-estimator.md)
- [Hoeffding decomposition of the paired empirical AUCs](paired-auc-hoeffding-decomposition.md)
- [Exact covariance of the paired empirical AUCs](paired-auc-exact-covariance.md)
- [Joint central limit theorem for the paired empirical AUCs](paired-auc-joint-central-limit-theorem.md)
- [Studentized DeLong contrast of paired ROC areas](delong-wald-contrast.md)

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, pp. 839–841.
- J. Xu, “On the bias in the AUC variance estimate,” [*Pattern Recognition Letters* 178 (2024), 62–68](https://pmc.ncbi.nlm.nih.gov/articles/PMC10768968/) (author manuscript), §§2–3.
- Further reading: M. S. Pepe, [*The Statistical Evaluation of Medical Tests for Classification and Prediction*](https://doi.org/10.1093/oso/9780198509844.003.0005), Oxford University Press (2003), ch. 5, pp. 96–129.
