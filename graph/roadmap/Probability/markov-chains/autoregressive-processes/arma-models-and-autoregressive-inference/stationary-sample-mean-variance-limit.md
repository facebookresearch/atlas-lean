# Long-run variance of a stationary sample mean

Let $(X_t)_{t\in\mathbb Z}$ be square-integrable real random variables on a probability space.
Assume second-order stationarity: $\mathbb E X_t=\mu$ and
$\operatorname{Cov}(X_t,X_{t+h})=\gamma(h)$ for all integers $t,h$, with $\mu$ and $\gamma(h)$
independent of $t$. For each positive integer $n$ put $\bar X_n=n^{-1}\sum_{t=1}^n X_t$.
If $\sum_{h\in\mathbb Z}|\gamma(h)|<\infty$, then

$$
\lim_{n\to\infty} n\,\mathbb E\bigl[(\bar X_n-\mu)^2\bigr]
=\sum_{h\in\mathbb Z}\gamma(h).
$$

## Depends on

- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Covariance as an integral of centred real variables](../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)

## Proof depends on

- [Variance of a finite sum](../../../moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Karl Gregory, *Preliminary Asymptotic Results under $m$-Dependence*, STAT 720, Time Series Analysis, University of South Carolina, Spring 2019, Lecture 3, [pp. 6–7, second limit for the sample mean](https://people.stat.sc.edu/gregorkb/STAT_720_sp_2019/STAT_720_sp_2019_Lec_03.pdf#page=6).
