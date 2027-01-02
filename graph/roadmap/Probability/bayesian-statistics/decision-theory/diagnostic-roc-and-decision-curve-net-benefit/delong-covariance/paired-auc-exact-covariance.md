# Exact covariance of the paired empirical AUCs

Under the sampling assumptions of the [paired AUC projection components](paired-auc-projection-components.md), let $n_1,n_0\ge2$ and $\Sigma_{11}=\operatorname{Cov}(H(X,Y))$ for independent case and control draws $X,Y$.
The covariance matrix of the empirical AUC vector is

$$\operatorname{Cov}(\widehat\theta)=
\frac{(n_0-1)\Sigma_{10}+(n_1-1)\Sigma_{01}+\Sigma_{11}}{n_1n_0}.$$

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, p. 840, (3)–(4): entrywise formula.
- J. Xu, “On the bias in the AUC variance estimate,” [*Pattern Recognition Letters* 178 (2024), 62–68](https://pmc.ncbi.nlm.nih.gov/articles/PMC10768968/) (author manuscript), §2.3, (9)–(10), and §3.3, Table 2: identification of the three cross moments.

## Depends on

- [Paired AUC projection components](paired-auc-projection-components.md)
- [Covariance matrix of a random vector](../../../../moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Conditional expectation given a function](../../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/cond-exp-ae-eq-cond-exp-given-fun.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Independence implies zero covariance](../../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
