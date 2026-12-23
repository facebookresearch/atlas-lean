# Sample variance as a U-statistic

For real observations $x_1,\ldots,x_n$ with $n\ge 2$, write $\bar x_n=n^{-1}\sum_{i=1}^n x_i$.
The sample variance with divisor $n-1$ is the U-statistic with kernel $h(x,y)=(x-y)^2/2$:

$$
\frac{1}{n-1}\sum_{i=1}^n (x_i-\bar x_n)^2
= \binom{n}{2}^{-1}\sum_{1\le i<j\le n} h(x_i,x_j).
$$

## Depends on

- [Sample mean](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-mean.md)
- [Sample variance with divisor $n-1$](../../../nonparametric-survival/potential-outcomes-and-causal-identification/sample-var.md)
- [U-statistic](../../../nonparametric-survival/u-statistics/u-statistic.md)

## Proof depends on

- [Sum of squared deviations about a point](../../../statistical-estimation/bias-and-mean-squared-error-of-estimators/sample-mean-sample-variance-and-sampling-distrib/sum-sq-sub-eq-sum-sq-sub-sample-mean-add.md)

## Sources

- Thomas S. Ferguson, [*U-Statistics*](https://www.math.ucla.edu/~tom/Stat200C/Ustat.pdf), UCLA, Statistics 200C, Spring 2005, §1, Definition 2 and (3)–(4), pp. 1–2, and §2, Example 1, (7)–(8), pp. 2–3.
