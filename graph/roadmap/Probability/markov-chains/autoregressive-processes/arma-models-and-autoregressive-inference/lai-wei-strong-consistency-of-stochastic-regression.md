# Lai–Wei strong consistency of least squares in stochastic regression

Least squares in stochastic regression with martingale-difference errors is strongly consistent whenever the minimal eigenvalue of the design information grows to infinity faster than the logarithm of the maximal eigenvalue, covering unstable autoregressions and adaptive control.

**Theorem (Lai–Wei).** Let $y_n = x_n^\top \beta + \varepsilon_n$, $n \ge 1$, with $\beta \in \mathbb{R}^p$ unknown, where $(\varepsilon_n)$ is a martingale difference sequence with respect to a filtration $(\mathcal{F}_n)$, $\sup_n \mathbb{E}[|\varepsilon_n|^\alpha \mid \mathcal{F}_{n-1}] < \infty$ almost surely for some $\alpha > 2$, and the regressors $x_n$ are $\mathcal{F}_{n-1}$-measurable. Let $N_n = \sum_{i=1}^n x_i x_i^\top$ with eigenvalues $\lambda_{\min}(N_n) \le \lambda_{\max}(N_n)$, and let $\hat\beta_n$ be the least squares estimator. Then on the event

$$
\Bigl\{ \lambda_{\min}(N_n) \to \infty \ \text{ and } \ \frac{\log \lambda_{\max}(N_n)}{\lambda_{\min}(N_n)} \to 0 \Bigr\}
$$

$\hat\beta_n \to \beta$ almost surely, with $\|\hat\beta_n - \beta\|^2 = O\bigl(\log \lambda_{\max}(N_n)/\lambda_{\min}(N_n)\bigr)$ almost surely.

## Expansion

- Nonnegative conditional moments and a strong law for predictably weighted martingale differences.
- An almost-sure logarithmic bound for the regression noise quadratic form.
- The smallest-eigenvalue bound for the squared estimation error and the almost-sure consistency criterion.

## Depends on

- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales, submartingales and supermartingales](../../../martingales/martingales-submartingales-and-supermartingales/martingale.md): martingale differences.
- [Predictable sequence](../../../martingales/martingales-submartingales-and-supermartingales/predictable-sequence.md): regressor coordinates.
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): conditional means and truncated moments.
- [Ordinary least-squares estimator](../../../linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md): the full-rank case.
- [Smallest eigenvalue](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-min.md)
- [Largest eigenvalue](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-max.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Least-squares estimate under the linear model](../../../linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator-add.md)
- [Block update of the regression noise quadratic form](block-update-of-the-regression-noise-quadratic-form.md)

## Related topics

- [Mann–Wald asymptotics of least squares in stochastic difference equations](mann-wald-asymptotics-of-least-squares-autoregression.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- T. L. Lai and C. Z. Wei, "Least squares estimates in stochastic regression models with applications to identification and control of dynamic systems", *The Annals of Statistics*, 1982, Theorem 1, <https://doi.org/10.1214/aos/1176345697>.
