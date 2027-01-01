# Box–Pierce and Ljung–Box portmanteau asymptotics

Residual autocorrelations of a correctly fitted ARMA model are asymptotically normal with an explicit covariance, so the sum of their squares is approximately chi-square with $m - p - q$ degrees of freedom when the number of lags $m$ is large.

**Theorem (Box–Pierce; Ljung–Box).** Let $(X_t)$ be a causal invertible ARMA($p, q$) process with minimal orders ($\phi$ and $\theta$ without common zeros, $\phi_p \ne 0$ if $p > 0$, $\theta_q \ne 0$ if $q > 0$) driven by i.i.d. noise $Z_t$ with mean zero and variance $\sigma^2 > 0$. Write $Z_t(\beta) = \theta(B)^{-1}\phi(B)X_t$ for the innovations as functions of $\beta = (\phi_1, \dots, \phi_p, \theta_1, \dots, \theta_q)$ and $u_t = -\partial Z_t(\beta)/\partial\beta$ at the true value, i.e. $u_t = (\phi(B)^{-1}Z_{t-1}, \dots, \phi(B)^{-1}Z_{t-p}, \theta(B)^{-1}Z_{t-1}, \dots, \theta(B)^{-1}Z_{t-q})^\top$, a function of the past. Let $I(\beta) = \sigma^{-2}\mathbb{E}[u_tu_t^\top]$ (nonsingular under minimality), and let $\hat\beta$ be an estimator with $\sqrt n(\hat\beta - \beta) = I(\beta)^{-1}n^{-1/2}\sum_{t=1}^n \sigma^{-2}u_tZ_t + o_P(1)$, as holds for the Gaussian quasi-maximum likelihood and conditional least squares estimators. Let $\hat Z_t$ be the fitted residuals and $\hat r(k) = \sum_{t=k+1}^n \hat Z_t \hat Z_{t-k} / \sum_{t=1}^n \hat Z_t^2$, with $\hat r(k) = 0$ if $\sum_t\hat Z_t^2 = 0$ (an event of probability tending to zero). For fixed $m \ge p + q$, let $X_m$ be the $m \times (p+q)$ matrix with rows $x_k^\top = \sigma^{-2}\mathbb{E}[Z_{t-k}u_t^\top]$, $k = 1, \dots, m$, which consist of the coefficients of $z^{k-1}$ in the power series of $1/\phi(z)$ and $1/\theta(z)$; then $X_m^\top X_m \to I(\beta)$ as $m \to \infty$. Then

$$
\sqrt{n}\,\bigl(\hat r(1), \dots, \hat r(m)\bigr)^\top \rightsquigarrow N_m\bigl(0,\ \Sigma_m\bigr), \qquad \Sigma_m = I_m - X_m I(\beta)^{-1} X_m^\top .
$$

$\Sigma_m$ has eigenvalue $1$ with multiplicity $m - p - q$ and $p + q$ further eigenvalues $\mu_{1,m}, \dots, \mu_{p+q,m} \in [0, 1)$, which tend to $0$ as $m \to \infty$. Hence $Q_{\mathrm{BP}} = n \sum_{k=1}^m \hat r(k)^2$ and $Q_{\mathrm{LB}} = n(n+2) \sum_{k=1}^m \hat r(k)^2/(n - k)$ both converge in distribution to $\chi^2_{m - p - q} + \sum_{i=1}^{p+q} \mu_{i,m}\, \chi^2_{1,i}$ with independent summands, which is close to $\chi^2_{m - p - q}$ for large $m$. For example, for an AR(1) model with coefficient $0 < |\phi| < 1$ the single extra eigenvalue is $\phi^{2m}$.

## Expansion

- Check the mixing martingale difference theorem's hypotheses for $\sigma^{-2}Z_t(Z_{t-1},\ldots,Z_{t-m},u_t^\top)^\top$ and compute the covariance blocks. For $r(k)$ defined as $\hat r(k)$ with the true innovations, handle the omitted initial terms and random denominator. Establish the $N_m(0,I_m)$ limit for $\sqrt n\,(r(1),\ldots,r(m))^\top$ without assuming fourth moments.
- Control the first-order expansion of the fitted residuals, including initialization, to obtain $\hat r(k) = r(k) - x_k^\top(\hat\beta - \beta) + o_P(n^{-1/2})$. Identify the cross-covariance $X_m I(\beta)^{-1}$ in the joint limit of $\sqrt n\,r$ and $\sqrt n(\hat\beta - \beta)$, and the covariance $\Sigma_m$ in the limit for $\sqrt n\,\hat r$.
- Prove full column rank of $X_m$ under minimality, establish the limit of $X_m^\top X_m$, and determine the multiplicities and limits of the eigenvalues of $\Sigma_m$. Deduce the weighted chi-square law for both statistics.

## Depends on

- [Pearson's chi-square theorem](../../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/tendsto-in-distribution-pearson-statisti.md)
- [Bartlett's formula for sample autocorrelations](bartlett-formula-for-sample-autocorrelations.md)

## Proof depends on

- [Pearson's chi-square theorem](../../../hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/tendsto-in-distribution-pearson-statisti.md)
- [Bartlett's formula for sample autocorrelations](bartlett-formula-for-sample-autocorrelations.md)
- [Causality criterion for a stationary ARMA solution](causality-criterion-for-arma.md)
- [Invertibility criterion for a stationary ARMA solution](invertibility-criterion-for-arma.md)
- [Separated times and Bernoulli blocks](../../../../Dynamics/ergodic-theory/mixing/correlation-transfer/separated-times-and-bernoulli-blocks.md)
- [Central limit theorem for mixing vector martingale differences](mixing-martingale-difference-clt.md)
- [Strong law of large numbers from the ergodic theorem](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)
- [Slutsky's theorem (scalar-multiple form)](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/smul-of-tendsto-in-measure-const.md)

## Sources

- G. E. P. Box and D. A. Pierce, "Distribution of residual autocorrelations in autoregressive-integrated moving average time series models", *Journal of the American Statistical Association*, 1970, Section 2, <https://doi.org/10.1080/01621459.1970.10481180>.
- G. M. Ljung and G. E. P. Box, "On a measure of lack of fit in time series models", *Biometrika*, 1978, Section 2, <https://doi.org/10.1093/biomet/65.2.297>.
