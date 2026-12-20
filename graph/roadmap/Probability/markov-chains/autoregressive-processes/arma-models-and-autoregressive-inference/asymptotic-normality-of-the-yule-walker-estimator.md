# Asymptotic normality of the Yule–Walker estimator

For a causal autoregression with i.i.d. noise, the Yule–Walker estimator obtained by solving the sample autocovariance equations is consistent and asymptotically normal with covariance $\sigma^2 \Gamma_p^{-1}$.

**Theorem (Yule–Walker asymptotics).** Let $(X_t)$ be the causal AR($p$) process $X_t - \phi_1 X_{t-1} - \dots - \phi_p X_{t-p} = Z_t$ with $(Z_t)$ i.i.d., mean zero, variance $\sigma^2 > 0$, and $\phi(z) \ne 0$ for $|z| \le 1$. Let $\hat\gamma(h) = n^{-1}\sum_{t=1}^{n-|h|} (X_{t+|h|} - \bar X_n)(X_t - \bar X_n)$, $\hat\Gamma_p = [\hat\gamma(i-j)]_{i,j=1}^p$ and $\hat\gamma_p = (\hat\gamma(1), \dots, \hat\gamma(p))^\top$. Define the Yule–Walker estimators by $\hat\phi = \hat\Gamma_p^{-1}\hat\gamma_p$ when $\hat\Gamma_p$ is nonsingular and $\hat\phi = 0$ otherwise, and $\hat\sigma^2 = \hat\gamma(0) - \hat\phi^\top\hat\gamma_p$. Then $\mathbb{P}(\hat\Gamma_p \text{ singular}) \to 0$, $\hat\sigma^2 \to \sigma^2$ in probability, and

$$
\sqrt{n}\,(\hat\phi - \phi) \rightsquigarrow N_p\bigl(0, \sigma^2 \Gamma_p^{-1}\bigr), \qquad \Gamma_p = [\gamma(i - j)]_{i,j=1}^p .
$$

## Expansion

Write $\mathbf X_{t-1} = (X_{t-1}, \ldots, X_{t-p})^\top$ and
$S_n = n^{-1/2}\sum_{t=1}^n \mathbf X_{t-1} Z_t$. The remaining results are:

- Convergence in probability of $\hat\gamma(h)$ to $\gamma(h)$ for $0 \le h \le p$ and of $\hat\Gamma_p$ to the positive definite matrix $\Gamma_p$.
- Vanishing probability of singularity of $\hat\Gamma_p$ and convergence in probability of $\hat\Gamma_p^{-1}$ to $\Gamma_p^{-1}$, with the sample inverse set to zero on singular samples.
- The linearization $\sqrt n\,(\hat\phi - \phi) - \hat\Gamma_p^{-1} S_n \to 0$ in probability.
- The conditional Lindeberg condition for the summands of $S_n$ and convergence in probability of the sum of their conditional covariance matrices to $\sigma^2\Gamma_p$. For the $t$th summand the conditioning is on $\sigma(Z_s : s < t)$.
- The Gaussian limit $S_n \rightsquigarrow N_p(0,\sigma^2\Gamma_p)$ and consistency of $\hat\sigma^2$.
- The limit $A_n Y_n + R_n \rightsquigarrow A Y$ for random matrices $A_n$ and vectors $Y_n,R_n$ when $Y_n \rightsquigarrow Y$ and $A_n,R_n$ converge in probability to a constant matrix $A$ and zero, respectively.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate Yule–Walker equations and block-Toeplitz positive definiteness](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-yule-walker-equations.md)
- [Causal filter representation of an ARMA solution](causal-filter-representation.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate Yule–Walker equations and block-Toeplitz positive definiteness](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-yule-walker-equations.md)
- [Existence and uniqueness of a stationary ARMA solution](stationary-solution-criterion-for-arma.md)
- [Causality criterion for a stationary ARMA solution](causality-criterion-for-arma.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)
- [Continuity of matrix inversion](continuity-of-matrix-inversion.md)
- [Continuous mapping for convergence in probability to a constant](../../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 8.1.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
- H. B. Mann and A. Wald, "On the statistical treatment of linear stochastic difference equations", *Econometrica*, 1943, Section 6, <https://doi.org/10.2307/1905674>.
