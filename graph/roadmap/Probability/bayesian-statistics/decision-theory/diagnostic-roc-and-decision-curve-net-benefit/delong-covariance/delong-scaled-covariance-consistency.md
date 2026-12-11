# Consistency of the scaled DeLong covariance estimator

Consider independent i.i.d. case and control sequences of paired $\mathbb R^2$-valued scores, with fixed laws within each cohort. Use their first $n_1$ and $n_0$ observations, where $n_1,n_0\to\infty$, $N=n_1+n_0$, and $n_1/N\to\lambda\in(0,1)$. Use the [DeLong covariance estimator](delong-structural-components-estimator.md) and the $\Sigma$ of the [paired AUC central limit theorem](paired-auc-joint-central-limit-theorem.md). Then

$$N\widehat\Sigma\xrightarrow{p}\Sigma$$

entrywise.

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, pp. 840–841: consistent estimates of the scaled variance for linear functions of the AUC vector.
- A. Wunderlich and F. Noo, “A nonparametric procedure for comparing the areas under correlated LROC curves,” [*IEEE Transactions on Medical Imaging* 31(11) (2012), 2050–2061](https://pmc.ncbi.nlm.nih.gov/articles/PMC3619029/) (author manuscript), Appendix D, (44), and Appendix E, opening paragraph and the sentence after Lemma 4: the scaled estimator limit in the localization ROC setting.

## Depends on

- [DeLong covariance estimator](delong-structural-components-estimator.md)
- [Joint CLT and its covariance](paired-auc-joint-central-limit-theorem.md)

## Proof depends on

- [Consistency of the two component covariance matrices](delong-structural-components-consistency.md)
