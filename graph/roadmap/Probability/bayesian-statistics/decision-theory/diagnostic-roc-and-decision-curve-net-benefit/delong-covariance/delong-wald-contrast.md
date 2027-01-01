# Studentized DeLong contrast of paired ROC areas

Consider independent i.i.d. case and control sequences of paired $\mathbb R^2$-valued scores, with fixed laws within each cohort. Use their first $n_1$ and $n_0$ observations, where $n_1,n_0\to\infty$, $N=n_1+n_0$, and $n_1/N\to\lambda\in(0,1)$. Use the $\Sigma$ of the [paired AUC central limit theorem](paired-auc-joint-central-limit-theorem.md) and the [DeLong covariance estimator](delong-structural-components-estimator.md). For fixed $c\in\mathbb R^2$ with $c^\mathsf T\Sigma c>0$, the studentized contrast satisfies

$$\frac{c^\mathsf T(\widehat\theta-\theta)}{\sqrt{c^\mathsf T\widehat\Sigma c}}\xrightarrow{d}\mathcal N(0,1).$$

The statistic is set to zero when the estimated contrast variance is nonpositive.
Under $H_0:c^\mathsf T\theta=0$ the numerator is $c^\mathsf T\widehat\theta$.
In particular, $c=(1,-1)^\mathsf T$ compares the two areas.

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, “Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach,” [*Biometrics* 44(3) (1988), 837–845](https://doi.org/10.2307/2531595), §2, p. 841: standard-normal limit for a studentized single linear contrast.

## Depends on

- [DeLong covariance estimator](delong-structural-components-estimator.md)
- [Joint CLT and its covariance](paired-auc-joint-central-limit-theorem.md)

## Proof depends on

- [Consistency of the scaled DeLong covariance estimator](delong-scaled-covariance-consistency.md)
- [Continuous mapping for convergence in probability](../../../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-in-measure-comp-continuous.md)
- [Slutsky’s theorem](../../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)
