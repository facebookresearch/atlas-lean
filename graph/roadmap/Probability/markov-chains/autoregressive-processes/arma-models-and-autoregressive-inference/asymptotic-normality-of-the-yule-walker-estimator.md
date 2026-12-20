# Asymptotic normality of the Yule–Walker estimator

For a causal autoregression with i.i.d. noise, the Yule–Walker estimator obtained by solving the sample autocovariance equations is consistent and asymptotically normal with covariance $\sigma^2 \Gamma_p^{-1}$.

**Theorem (Yule–Walker asymptotics).** Let $(X_t)$ be the causal AR($p$) process $X_t - \phi_1 X_{t-1} - \dots - \phi_p X_{t-p} = Z_t$ with $(Z_t)$ i.i.d., mean zero, variance $\sigma^2 > 0$, and $\phi(z) \ne 0$ for $|z| \le 1$. Let $\hat\gamma(h) = n^{-1}\sum_{t=1}^{n-|h|} (X_{t+|h|} - \bar X_n)(X_t - \bar X_n)$, $\hat\Gamma_p = [\hat\gamma(i-j)]_{i,j=1}^p$ and $\hat\gamma_p = (\hat\gamma(1), \dots, \hat\gamma(p))^\top$. Define the Yule–Walker estimators by $\hat\phi = \hat\Gamma_p^{-1}\hat\gamma_p$ when $\hat\Gamma_p$ is nonsingular and $\hat\phi = 0$ otherwise, and $\hat\sigma^2 = \hat\gamma(0) - \hat\phi^\top\hat\gamma_p$. Then $\mathbb{P}(\hat\Gamma_p \text{ singular}) \to 0$, $\hat\sigma^2 \to \sigma^2$ in probability, and

$$
\sqrt{n}\,(\hat\phi - \phi) \rightsquigarrow N_p\bigl(0, \sigma^2 \Gamma_p^{-1}\bigr), \qquad \Gamma_p = [\gamma(i - j)]_{i,j=1}^p .
$$

## Expansion

The node needs: consistency $\hat\gamma(h) \to \gamma(h)$ by the ergodic theorem for the causal linear process, hence $\hat\Gamma_p \to \Gamma_p$, which is positive definite because $\sigma^2 > 0$; so the singular event (possible in finite samples, e.g. when all observations coincide) has probability tending to zero and the fallback value is irrelevant asymptotically; the identity $\hat\phi - \phi = \hat\Gamma_p^{-1}(n^{-1}\sum_t \mathbf{X}_{t-1} Z_t) + o_P(n^{-1/2})$ with $\mathbf{X}_{t-1} = (X_{t-1}, \dots, X_{t-p})^\top$; and the Lindeberg martingale central limit theorem for $n^{-1/2}\sum_t \mathbf{X}_{t-1} Z_t$, whose conditional covariance converges to $\sigma^2\Gamma_p$. Slutsky's lemma combines these.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate Yule–Walker equations and block-Toeplitz positive definiteness](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-yule-walker-equations.md)
- [Causality and invertibility criteria for ARMA processes](causality-and-invertibility-of-arma-processes.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Multivariate Yule–Walker equations and block-Toeplitz positive definiteness](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/multivariate-yule-walker-equations.md)
- [Causality and invertibility criteria for ARMA processes](causality-and-invertibility-of-arma-processes.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 8.1.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
- H. B. Mann and A. Wald, "On the statistical treatment of linear stochastic difference equations", *Econometrica*, 1943, Section 6, <https://doi.org/10.2307/1905674>.
