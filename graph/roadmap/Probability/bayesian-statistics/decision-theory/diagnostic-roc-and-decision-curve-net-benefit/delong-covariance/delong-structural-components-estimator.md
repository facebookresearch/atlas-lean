# DeLong estimator from case and control placement vectors

Let the paired samples and $H$ be as in the [paired AUC projection components](paired-auc-projection-components.md), with $n_1,n_0\ge2$. Their case and control placement vectors (structural components) are

$$V_{10,i}=\frac1{n_0}\sum_{j=1}^{n_0}H(X_i,Y_j),\qquad
V_{01,j}=\frac1{n_1}\sum_{i=1}^{n_1}H(X_i,Y_j).$$

Their respective within-cohort averages are both the empirical AUC vector $\widehat\theta$.
The two sample covariance matrices and the DeLong estimator are

$$S_{10}=\frac1{n_1-1}\sum_{i=1}^{n_1}(V_{10,i}-\widehat\theta)(V_{10,i}-\widehat\theta)^\mathsf T,$$

$$S_{01}=\frac1{n_0-1}\sum_{j=1}^{n_0}(V_{01,j}-\widehat\theta)(V_{01,j}-\widehat\theta)^\mathsf T,$$

$$\widehat\Sigma=\frac{S_{10}}{n_1}+\frac{S_{01}}{n_0}.$$

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, p. 840: placement values and all three matrices.
- J. Xu, “On the bias in the AUC variance estimate,” [*Pattern Recognition Letters* 178 (2024), 62–68](https://pmc.ncbi.nlm.nih.gov/articles/PMC10768968/) (author manuscript), §§2.2–2.3, (6), (11) and (12a)–(12b): entrywise estimator.

## Depends on

- [Paired AUC projections and the paired AUC vector](paired-auc-projection-components.md)
- [Entries of the sample covariance matrix](../../../../statistical-estimation/bias-and-mean-squared-error-of-estimators/unbiasedness-of-the-sample-covariance/sample-cov-entry.md)
