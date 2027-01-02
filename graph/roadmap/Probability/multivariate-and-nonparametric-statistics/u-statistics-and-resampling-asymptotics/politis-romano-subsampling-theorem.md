# Politis–Romano subsampling theorem

Recomputing a statistic on all blocks of size $b$ and rescaling approximates its sampling distribution consistently under minimal assumptions: only a limit law at a known rate $\tau_n$ and weak dependence, with $b \to \infty$, $b/n \to 0$ and $\tau_b/\tau_n \to 0$.

**Theorem (Politis–Romano).** Let $X_1, X_2, \dots$ be a strictly stationary $\alpha$-mixing sequence with mixing coefficients $\alpha_X(k) \to 0$, let $\hat\theta_n = \hat\theta_n(X_1, \dots, X_n)$ estimate $\theta$, and suppose $\tau_n(\hat\theta_n - \theta) \rightsquigarrow J$ for a known normalizing sequence $\tau_n \to \infty$ and a limit law $J$ with distribution function continuous at $x$. Let $b = b_n \to \infty$ with $b/n \to 0$ and $\tau_b/\tau_n \to 0$, let $\hat\theta_{b,i} = \hat\theta_b(X_i, \dots, X_{i+b-1})$, and define the subsampling distribution

$$
L_{n,b}(x) = \frac{1}{n - b + 1}\sum_{i=1}^{n-b+1} \mathbf{1}\bigl\{ \tau_b(\hat\theta_{b,i} - \hat\theta_n) \le x \bigr\}.
$$

Then $L_{n,b}(x) \to J(x)$ in probability. If $J$ is continuous, $\sup_x |L_{n,b}(x) - J(x)| \to 0$ in probability, and the subsampling quantiles yield confidence intervals with asymptotically correct coverage.

## Expansion

The node needs: the replacement of $\hat\theta_n$ by $\theta$ in $L_{n,b}$, justified by $\tau_b(\hat\theta_n - \theta) = (\tau_b/\tau_n)O_P(1) \to 0$; the mean of the infeasible statistic $U_{n,b}(x) = (n-b+1)^{-1}\sum_i\mathbf{1}\{\tau_b(\hat\theta_{b,i} - \theta) \le x\}$, which equals the law of $\tau_b(\hat\theta_b - \theta)$ by stationarity and tends to $J(x)$; a variance bound for $U_{n,b}(x)$ of order $b/n + \sum_{k \le n}\alpha_X(k)/n$, using covariance inequalities for indicators of mixing sequences; and Pólya's theorem for uniform convergence when $J$ is continuous.

## Depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [The bootstrap of the maximum has an atom of mass $1 - e^{-1}$ at $0$](../../statistical-estimation/bootstrap-and-the-mallows-metric/tendsto-bootstrap-prob-max.md)

## Proof depends on

- [Bickel–Freedman bootstrap central limit theorem for the mean](../../statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-tendsto-gaussian-real.md)
- [The bootstrap of the maximum has an atom of mass $1 - e^{-1}$ at $0$](../../statistical-estimation/bootstrap-and-the-mallows-metric/tendsto-bootstrap-prob-max.md)

## Sources

- D. N. Politis and J. P. Romano, "Large sample confidence regions based on subsamples under minimal assumptions", *The Annals of Statistics*, 1994, Theorem 3.1, <https://doi.org/10.1214/aos/1176325770>.
