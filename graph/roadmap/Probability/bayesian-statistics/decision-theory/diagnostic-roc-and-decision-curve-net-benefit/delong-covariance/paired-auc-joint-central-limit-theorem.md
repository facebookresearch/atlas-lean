# Joint central limit theorem for the paired empirical AUCs

Consider independent i.i.d. case and control sequences of paired $\mathbb R^2$-valued scores, with fixed laws within each cohort. Use their first $n_1$ and $n_0$ observations, where $n_1,n_0\to\infty$, $N=n_1+n_0$, and $n_1/N\to\lambda\in(0,1)$. Use the [paired AUC projection components](paired-auc-projection-components.md) and let

$$\Sigma=\frac{\Sigma_{10}}{\lambda}+\frac{\Sigma_{01}}{1-\lambda}.$$

Then the joint limiting law is

$$\sqrt N\,(\widehat\theta-\theta)\xrightarrow{d}\mathcal N_2(0,\Sigma).$$

The centered normal law can be singular: a linear projection with zero limiting variance is a point mass at zero.

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, p. 840, last paragraph: asymptotic normality of each linear contrast and its scaled variance.
- A. Wunderlich and F. Noo, “A nonparametric procedure for comparing the areas under correlated LROC curves,” [*IEEE Transactions on Medical Imaging* 31(11) (2012), 2050–2061](https://pmc.ncbi.nlm.nih.gov/articles/PMC3619029/) (author manuscript), Appendix E, Lemma 4: the joint limit and covariance structure for a vector of two-sample localization ROC U-statistics.

## Depends on

- [Paired AUC projection components](paired-auc-projection-components.md)
- [Covariance matrix of a random vector](../../../../moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Hoeffding decomposition of the paired empirical AUCs](paired-auc-hoeffding-decomposition.md)
- [Multivariate central limit theorem for i.i.d. vectors](../../../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Covariance matrices are positive semidefinite](../../../../moments/variances-and-covariances/covariance-matrices/pos-semidef-covariance-matrix.md)
- [Characteristic function of an independent sum](../../../../characteristic-functions/independence-and-characteristic-functions/char-fun-map-add-eq-mul.md)
- [Lévy’s continuity theorem](../../../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [Cramér–Wold device](../../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)
- [Chebyshev’s inequality](../../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
