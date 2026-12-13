# Mann–Wald asymptotics of least squares in stochastic difference equations

Least squares estimators of the coefficients of a stable autoregression are consistent and asymptotically normal with covariance $\sigma^2\Gamma_p^{-1}$ whatever the noise distribution, as long as the noise is i.i.d. with finite fourth moment.

**Theorem (Mann–Wald).** Let $X_t = \phi_1 X_{t-1} + \dots + \phi_p X_{t-p} + Z_t$ for $t \ge 1$, with fixed initial values $X_0, \dots, X_{1-p}$, i.i.d. noise $(Z_t)$ with mean zero, variance $\sigma^2 > 0$ and $\mathbb{E}Z_t^4 < \infty$, and all zeros of $\phi(z) = 1 - \sum_j \phi_j z^j$ outside the closed unit disc. Let $\hat\phi_n$ minimize $\sum_{t=1}^n (X_t - \sum_j b_j X_{t-j})^2$ over $b \in \mathbb{R}^p$. Then $\hat\phi_n \to \phi$ almost surely and

$$
\sqrt{n}\,(\hat\phi_n - \phi) \rightsquigarrow N_p\bigl(0, \sigma^2 \Gamma_p^{-1}\bigr),
$$

where $\Gamma_p$ is the autocovariance matrix of the stationary solution; moreover $n^{-1}\sum_t (X_t - \hat\phi_n^\top \mathbf{X}_{t-1})^2 \to \sigma^2$ almost surely.

## Expansion

The node needs: the ergodic theorem (or a strong law for stable linear recursions) giving $n^{-1}\sum_t \mathbf{X}_{t-1}\mathbf{X}_{t-1}^\top \to \Gamma_p$ almost surely regardless of fixed initial values; the martingale structure of $\sum_t \mathbf{X}_{t-1} Z_t$ with respect to the natural filtration; the martingale central limit theorem with the conditional Lindeberg condition implied by the fourth moment; and Slutsky's lemma applied to $\sqrt n(\hat\phi_n - \phi) = (n^{-1}\sum \mathbf{X}_{t-1}\mathbf{X}_{t-1}^\top)^{-1} n^{-1/2}\sum \mathbf{X}_{t-1} Z_t$.

## Depends on

- [Causality and invertibility criteria for ARMA processes](causality-and-invertibility-of-arma-processes.md)

## Proof depends on

- [Causality and invertibility criteria for ARMA processes](causality-and-invertibility-of-arma-processes.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)
- [Asymptotic normality of the Yule–Walker estimator](asymptotic-normality-of-the-yule-walker-estimator.md)

## Sources

- H. B. Mann and A. Wald, "On the statistical treatment of linear stochastic difference equations", *Econometrica*, 1943, Theorems 1 and 2, <https://doi.org/10.2307/1905674>.
