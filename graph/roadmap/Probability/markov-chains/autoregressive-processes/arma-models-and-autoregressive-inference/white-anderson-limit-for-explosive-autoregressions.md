# White–Anderson limit theorem for explosive autoregressions

In an explosive first-order autoregression the least squares estimator converges at geometric rate; with Gaussian noise its normalized error has a standard Cauchy limit, and in general the limit is a ratio of independent copies of a noise series.

**Theorem (White; Anderson).** Let $X_0 = 0$ and $X_t = \beta X_{t-1} + Z_t$ for $t \ge 1$, where $|\beta| > 1$ and $(Z_t)$ are i.i.d. with mean zero and finite variance $\sigma^2 > 0$. Let $U = \sum_{s=1}^\infty \beta^{-s} Z_s$ and assume $\mathbb{P}(U = 0) = 0$ (true for instance if $Z_1$ has an atomless law). Let $\hat\beta_n = \sum_{t=1}^n X_t X_{t-1} / \sum_{t=1}^n X_{t-1}^2$ when the denominator is positive and $\hat\beta_n = 0$ otherwise (an event whose probability tends to zero because $P(U = 0) = 0$). Then

$$
\frac{\beta^n}{\beta^2 - 1}\, (\hat\beta_n - \beta) \rightsquigarrow \frac{U'}{U},
$$

where $U'$ is an independent copy of $U$. If the $Z_t$ are $N(0, \sigma^2)$, then $U$ and $U'$ are independent centred normals with equal variances, so the limit is the standard Cauchy distribution, and by its symmetry the same limit holds with $\beta^n$ replaced by $|\beta|^n$.

## Expansion

Write $U_n=\sum_{s=1}^n\beta^{-s}Z_s$, $R_n=\sum_{s=1}^n\beta^{-s}Z_{n+1-s}$ and $D_n=\sum_{t=1}^n X_{t-1}^2$. The remaining results are:

- $\beta^{-n}X_n=U_n\to U$ almost surely and in $L^2$, and $\mathbb P(U=0)=0$ whenever $Z_1$ has an atomless law.
- $\beta^{-2n}D_n\to U^2/(\beta^2-1)$ almost surely and $\mathbb P(D_n=0)\to 0$.
- $R_n$ has the law of $U_n$, and $(R_n,U)\rightsquigarrow(U',U)$ with independent coordinates in the limit.
- $\beta^{-n}\sum_{t=1}^n X_{t-1}Z_t-U R_n\to 0$ in probability.
- The ratio of independent centred normal variables of the same positive variance has the standard Cauchy law.
- For $\beta<-1$, the error normalized by $|\beta|^n/(\beta^2-1)$ converges in distribution to $U'/U$ along even indices and to $-U'/U$ along odd indices.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Gaussian distribution on the real line](../../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Cauchy distribution with location and scale](../../../distributions/continuous/the-cauchy-distribution-including-zero-scale/location-and-nonnegative-scale.md)
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

- [Variance of a finite sum](../../../moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [The $L^p$ martingale convergence theorem](../../../martingales/martingale-convergence-theorems/tendsto-e-lp-norm-limit-process-of-e-lp.md)
- [Joint law of a finite independent family](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Independence of measurable functions of disjoint blocks](../../../foundations/independence-and-zero-one-laws/i-indep-fun-block-functions.md)
- [Joint convergence in distribution of independent blocks](../../../random-walks/tendsto-in-distribution-to-lp-of-indep-f.md)
- [Slutsky's theorem (sum form)](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/add-of-tendsto-in-measure-const.md)
- [Continuous mapping theorem on a Polish space](../../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [Series of independent centred Gaussians](../../../distributions/continuous/gaussian-and-log-normal-laws/exists-tendsto-e-lp-norm-sum-has-law-gau.md)

## Sources

- J. S. White, "The limiting distribution of the serial correlation coefficient in the explosive case", *The Annals of Mathematical Statistics*, 1958, Theorem, <https://doi.org/10.1214/aoms/1177706450>.
- T. W. Anderson, "On asymptotic distributions of estimates of parameters of stochastic difference equations", *The Annals of Mathematical Statistics*, 1959, Theorem 2.3, <https://doi.org/10.1214/aoms/1177706198>.
