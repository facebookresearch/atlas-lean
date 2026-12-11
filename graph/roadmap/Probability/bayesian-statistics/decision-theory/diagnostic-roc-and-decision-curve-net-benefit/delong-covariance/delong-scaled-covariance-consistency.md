# Consistency of the scaled DeLong covariance estimator

Consider independent i.i.d. case and control sequences of paired $\mathbb R^2$-valued scores, with fixed laws within each cohort. Use their first $n_1$ and $n_0$ observations, where $n_1,n_0\to\infty$, $N=n_1+n_0$, and $n_1/N\to\lambda\in(0,1)$. Use the [DeLong covariance estimator](delong-structural-components-estimator.md) $\widehat\Sigma$ and the $\Sigma$ of the [paired AUC central limit theorem](paired-auc-joint-central-limit-theorem.md). Then for every fixed $c\in\mathbb R^2$,

$$N\,c^\mathsf T\widehat\Sigma c\xrightarrow{p}c^\mathsf T\Sigma c.$$

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, last paragraph of p. 840 and first two paragraphs of p. 841. For a linear contrast the gradient is constant, so the reported consistency for smooth functions gives the displayed scaled variance limit.
- A. Wunderlich and F. Noo, “A nonparametric procedure for comparing the areas under correlated LROC curves,” [*IEEE Transactions on Medical Imaging* 31(11) (2012), 2050–2061](https://pmc.ncbi.nlm.nih.gov/articles/PMC3619029/) (author manuscript), Appendix D, (44), and Appendix E, opening paragraph and the sentence after Lemma 4: the scaled estimator limit in the localization ROC setting.

## Depends on

- [DeLong covariance estimator](delong-structural-components-estimator.md)
- [Joint CLT and its covariance](paired-auc-joint-central-limit-theorem.md)

## Proof depends on

- [Conditional expectation given a function](../../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/cond-exp-ae-eq-cond-exp-given-fun.md)
- [L² weak law of large numbers](../../../../laws-of-large-numbers/l2-weak-law-of-large-numbers/l2-weak-law.md)
- [Chebyshev’s inequality](../../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Continuous mapping for convergence in probability](../../../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-in-measure-comp-continuous.md)
