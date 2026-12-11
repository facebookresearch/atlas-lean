# Consistency of the two structural-component covariance matrices

Use the [paired AUC projection components](paired-auc-projection-components.md) and [DeLong covariance estimator](delong-structural-components-estimator.md) on two independent samples of paired scores, each i.i.d. within its own cohort. As $n_1\to\infty$ and $n_0\to\infty$ for fixed cohort laws,

$$S_{10}\xrightarrow{p}\Sigma_{10},\qquad S_{01}\xrightarrow{p}\Sigma_{01}$$

entrywise. No condition on the ratio of the two sample sizes is needed for these two component limits.

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, pp. 840–841, attributes consistency of the structural-components method to Sen (1960).
- A. Wunderlich and F. Noo, “A nonparametric procedure for comparing the areas under correlated LROC curves,” [*IEEE Transactions on Medical Imaging* 31(11) (2012), 2050–2061](https://pmc.ncbi.nlm.nih.gov/articles/PMC3619029/) (author manuscript), Appendix D, Lemma 3 and (36)–(43): component convergence for the localization ROC kernel. The proof uses two-sample averages of bounded kernels and applies to the half-tie kernel here.

## Depends on

- [Paired AUC projection components](paired-auc-projection-components.md)
- [DeLong covariance estimator](delong-structural-components-estimator.md)

## Proof depends on

- [Conditional expectation given a function](../../../../foundations/conditional-expectation/cond-exp-ae-eq-cond-exp-given-fun.md)
- [L² weak law of large numbers](../../../../laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)
- [Chebyshev’s inequality](../../../../moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
