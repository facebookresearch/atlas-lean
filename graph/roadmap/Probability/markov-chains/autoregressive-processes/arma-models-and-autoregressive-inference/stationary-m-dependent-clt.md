# Central limit theorem for stationary $m$-dependent sequences

Fix an integer $m\ge 0$. Let $(X_t)_{t\in\mathbb Z}$ be a strictly stationary sequence of
real random variables on a probability space: shifting all time indices by the same integer
preserves every finite-dimensional distribution. Assume $\mathbb E X_0=0$ and
$\mathbb E[X_0^2]<\infty$. Suppose the sequence is $m$-dependent, meaning that for each
integer $t$ the two $\sigma$-fields

$$
\sigma(X_s:s\le t) \qquad\text{and}\qquad \sigma(X_s:s\ge t+m+1)
$$

are independent. Write $\gamma(h)=\operatorname{Cov}(X_0,X_h)$ for $h\in\mathbb Z$ and
$v_m=\sum_{h=-m}^m\gamma(h)$. If $v_m\ne 0$, then

$$
\frac{1}{\sqrt n}\sum_{t=1}^{n} X_t \;\Rightarrow\; N(0,v_m)
\qquad (n\to\infty),
$$

where $\Rightarrow$ denotes convergence in distribution and the normal law on the right
has mean zero and variance $v_m$.

## Depends on

- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Covariance as an integral of centred real variables](../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)
- [Gaussian distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Independent square-integrable variables have zero covariance](../../../moments/variances-and-covariances/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)
- [Long-run variance of a stationary sample mean](stationary-sample-mean-variance-limit.md)
- [Multivariate central limit theorem](../../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Slutsky's theorem (scalar-multiple form)](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)
- [Chebyshev's inequality](../../../moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Weak convergence by successive approximation](weak-convergence-by-successive-approximation.md)

## Sources

- Karl Gregory, *Preliminary Asymptotic Results under $m$-Dependence*, STAT 720, Time Series Analysis, University of South Carolina, Spring 2019, Lecture 3, [p. 1, definition; p. 2, theorem (ii); pp. 3–5, proof](https://people.stat.sc.edu/gregorkb/STAT_720_sp_2019/STAT_720_sp_2019_Lec_03.pdf#page=1).
