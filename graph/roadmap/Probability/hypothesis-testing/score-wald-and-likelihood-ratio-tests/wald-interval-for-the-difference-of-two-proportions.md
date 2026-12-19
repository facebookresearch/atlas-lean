# Wald interval for the difference of two proportions

Let $m, n \ge 1$ be the sizes of two samples, let $x \in \{0, 1, \dots, m\}$ and $y \in \{0, 1, \dots, n\}$ be their numbers of successes, and let $\hat p_1 = x/m$ and $\hat p_2 = y/n$ be the sample proportions. For $0 < \alpha < 1$ let $z = Q(1 - \alpha/2)$, where $Q$ is the quantile function of the standard normal distribution, the distribution whose cumulative distribution function is the standard normal cdf $\Phi$. The Wald interval at confidence level $1 - \alpha$ for the difference of the two population proportions is the Wald interval with point estimate $\hat p_1 - \hat p_2$, standard error $\sqrt V$ and critical value $z$,

$$\left[\hat p_1 - \hat p_2 - z\sqrt{V},\ \hat p_1 - \hat p_2 + z\sqrt{V}\right], \qquad V = \frac{\hat p_1(1 - \hat p_1)}{m} + \frac{\hat p_2(1 - \hat p_2)}{n}.$$

The page assumes that the interval contains its two endpoints.

## Depends on

- [Wald interval](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-inference-for-survival-estimators/wald-interval.md)
- [Standard normal CDF](../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Quantile function of a real measure](../../distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Sources

- D. M. Diez, M. Çetinkaya-Rundel and C. D. Barr, *OpenIntro Statistics*, 4th ed., OpenIntro, 2019 (version read: the PDF updated 12 August 2019), §5.2.3, pp. 183–184 (the critical value $z^\star$ of a confidence level), §6.2.1, p. 217 (the standard error of $\hat p_1 - \hat p_2$), and §6.2.2, pp. 217–218 (the interval, with the sample proportions in the standard error, Example 6.12).
- National Institute of Standards and Technology, *Dataplot Reference Manual*, "Difference of Proportion Confidence Limits", <https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/diffprop.htm>, read 15 December 2026 (the name of the interval).
