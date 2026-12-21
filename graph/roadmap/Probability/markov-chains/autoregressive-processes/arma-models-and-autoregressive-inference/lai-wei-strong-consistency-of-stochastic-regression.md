# Lai–Wei strong consistency of least squares in stochastic regression

Least squares in stochastic regression with martingale-difference errors is strongly consistent whenever the minimal eigenvalue of the design information grows to infinity faster than the logarithm of the maximal eigenvalue, covering unstable autoregressions and adaptive control.

**Theorem (Lai–Wei).** Let $y_n = x_n^\top \beta + \varepsilon_n$, $n \ge 1$, with $\beta \in \mathbb{R}^p$ unknown, where $(\varepsilon_n)$ is a martingale difference sequence with respect to a filtration $(\mathcal{F}_n)$, $\sup_n \mathbb{E}[|\varepsilon_n|^\alpha \mid \mathcal{F}_{n-1}] < \infty$ almost surely for some $\alpha > 2$, and the regressors $x_n$ are $\mathcal{F}_{n-1}$-measurable. Let $N_n = \sum_{i=1}^n x_i x_i^\top$ with eigenvalues $\lambda_{\min}(N_n) \le \lambda_{\max}(N_n)$, and let $\hat\beta_n$ be the least squares estimator. Then on the event

$$
\Bigl\{ \lambda_{\min}(N_n) \to \infty \ \text{ and } \ \frac{\log \lambda_{\max}(N_n)}{\lambda_{\min}(N_n)} \to 0 \Bigr\}
$$

$\hat\beta_n \to \beta$ almost surely, with $\|\hat\beta_n - \beta\|^2 = O\bigl(\log \lambda_{\max}(N_n)/\lambda_{\min}(N_n)\bigr)$ almost surely.

## Expansion

The node needs: the recursive (rank-one update) form of least squares; the identity $\hat\beta_n - \beta = N_n^{-1}\sum_i x_i\varepsilon_i$; a martingale strong law for weighted sums $\sum_i u_i \varepsilon_i$ with predictable weights, bounding it by $O((\sum u_i^2)^{1/2}(\log\sum u_i^2)^{1/2 + \delta})$ or better; and the key estimate $Q_n = (\sum x_i\varepsilon_i)^\top N_n^{-1}(\sum x_i\varepsilon_i) = O(\log\lambda_{\max}(N_n))$ almost surely, proved through the matrix inversion lemma and a telescoping of $\log\det N_n$. Combining with $\|\hat\beta_n - \beta\|^2 \le Q_n/\lambda_{\min}(N_n)$ gives the result.

## Depends on

- [Mann–Wald asymptotics of least squares in stochastic difference equations](mann-wald-asymptotics-of-least-squares-autoregression.md)

## Proof depends on

- [Mann–Wald asymptotics of least squares in stochastic difference equations](mann-wald-asymptotics-of-least-squares-autoregression.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- T. L. Lai and C. Z. Wei, "Least squares estimates in stochastic regression models with applications to identification and control of dynamic systems", *The Annals of Statistics*, 1982, Theorem 1, <https://doi.org/10.1214/aos/1176345697>.
