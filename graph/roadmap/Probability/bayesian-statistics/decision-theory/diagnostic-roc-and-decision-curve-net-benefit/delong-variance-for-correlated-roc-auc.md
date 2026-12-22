# DeLong nonparametric covariance for correlated ROC areas

For two diagnostic markers evaluated on the same sample of cases and controls, DeLong's structural-components estimator computes a consistent nonparametric covariance matrix for their empirical Mann–Whitney ROC areas using two-sample U-statistic projection components.

**Theorem (DeLong–DeLong–Clarke-Pearson covariance).** Let $X_1, \dots, X_{n_1} \in \mathbb{R}^2$ be i.i.d. paired marker scores from cases ($n_1 \ge 2$) and independently let $Y_1, \dots, Y_{n_0} \in \mathbb{R}^2$ be i.i.d. paired marker scores from controls ($n_0 \ge 2$). For each marker $r \in \{1, 2\}$, let $\psi(u, v) = \mathbf{1}_{u > v} + \tfrac{1}{2}\mathbf{1}_{u = v}$ be the Mann–Whitney kernel, let $\theta_r = \mathbb{E}[\psi(X_{1r}, Y_{1r})]$ be the population ROC area (with $\theta = (\theta_1, \theta_2)^\mathsf{T}$), let

$$\widehat{\theta}_r = \frac{1}{n_1 n_0} \sum_{i=1}^{n_1} \sum_{j=1}^{n_0} \psi(X_{ir}, Y_{jr})$$

be the empirical ROC area ([empirical AUC equals Mann–Whitney U](../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)) with $\hat{\theta} = (\widehat{\theta}_1, \widehat{\theta}_2)^\mathsf{T}$, and define the **projection functions** and **DeLong structural components** (placement values)

$$\psi_{10}^{(r)}(x) = \mathbb{E}\bigl[\psi(x_r, Y_{1r})\bigr], \qquad \psi_{01}^{(r)}(y) = \mathbb{E}\bigl[\psi(X_{1r}, y_r)\bigr],$$

$$V_{10}^{(r)}(X_i) = \frac{1}{n_0} \sum_{j=1}^{n_0} \psi(X_{ir}, Y_{jr}), \qquad V_{01}^{(r)}(Y_j) = \frac{1}{n_1} \sum_{i=1}^{n_1} \psi(X_{ir}, Y_{jr}).$$

Define the $2 \times 2$ population projection covariance matrices

$$\Sigma_{10} = \operatorname{Cov}\bigl(\psi_{10}^{(1)}(X_1), \psi_{10}^{(2)}(X_1)\bigr), \qquad \Sigma_{01} = \operatorname{Cov}\bigl(\psi_{01}^{(1)}(Y_1), \psi_{01}^{(2)}(Y_1)\bigr),$$

and form the unbiased-denominator sample covariance matrices $S_{10}, S_{01} \in \mathbb{R}^{2 \times 2}$ with divisors $n_1 - 1$ and $n_0 - 1$:

$$(S_{10})_{rs} = \frac{1}{n_1 - 1} \sum_{i=1}^{n_1} \bigl(V_{10}^{(r)}(X_i) - \widehat{\theta}_r\bigr)\bigl(V_{10}^{(s)}(X_i) - \widehat{\theta}_s\bigr),$$

$$(S_{01})_{rs} = \frac{1}{n_0 - 1} \sum_{j=1}^{n_0} \bigl(V_{01}^{(r)}(Y_j) - \widehat{\theta}_r\bigr)\bigl(V_{01}^{(s)}(Y_j) - \widehat{\theta}_s\bigr),$$

and put $\widehat{\Sigma} = n_1^{-1} S_{10} + n_0^{-1} S_{01}$. As $n_1, n_0 \to \infty$ with $n_1 / (n_1 + n_0) \to \lambda \in (0, 1)$, letting $\Sigma = \lambda^{-1} \Sigma_{10} + (1 - \lambda)^{-1} \Sigma_{01}$, we have $(n_1 + n_0)\widehat{\Sigma} \xrightarrow{p} \Sigma$ and

$$\sqrt{n_1 + n_0}\,(\widehat{\theta} - \theta) \xrightarrow{d} \mathcal{N}(0, \Sigma).$$

## Expansion

A complete expansion requires four leaf modules extending existing one-sample [U-statistics](../../../nonparametric-survival/u-statistics/u-statistic.md): (1) multivariate two-sample U-statistics and their Hoeffding/Hájek projection onto $\psi_{10}^{(r)}$ and $\psi_{01}^{(r)}$; (2) multivariate two-sample U-statistic CLT yielding $\Sigma = \lambda^{-1} \Sigma_{10} + (1 - \lambda)^{-1} \Sigma_{01}$; (3) Sen's structural-components consistency showing $S_{10} \xrightarrow{p} \Sigma_{10}$ and $S_{01} \xrightarrow{p} \Sigma_{01}$; and (4) under positive contrast variance $c^\mathsf{T} \Sigma c > 0$, the resulting Wald contrast test for $\widehat{\theta}_1 - \widehat{\theta}_2$.

## Depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [U-statistic](../../../nonparametric-survival/u-statistics/u-statistic.md)

## Proof depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [Variance of a U-statistic](../../../nonparametric-survival/u-statistics/variance-u-statistic.md)

## Sources

- E. R. DeLong, D. M. DeLong, and D. L. Clarke-Pearson, "Comparing the areas under two or more correlated receiver operating characteristic curves: a nonparametric approach", *Biometrics* 44(3) (1988), 837–845, Section 2 (structural components $V_{10}, V_{01}$ and covariance estimator), <https://doi.org/10.2307/2531595>.
- M. S. Pepe, *The Statistical Evaluation of Medical Tests for Classification and Prediction*, Oxford University Press (2003), Chapter 5, <https://www.worldcat.org/oclc/51553312>.
