# Asymptotic normality of the GARCH quasi-maximum likelihood estimator

The Gaussian quasi-maximum likelihood estimator of a strictly stationary GARCH model is strongly consistent and asymptotically normal under a fourth moment of the innovations only, without any moment condition on the observed process.

**Theorem (Francq–Zakoïan; Berkes–Horváth–Kokoszka).** Let $\epsilon_t = \sigma_t \eta_t$ with $\sigma_t^2 = \omega_0 + \sum_{i=1}^q \alpha_{0i}\epsilon_{t-i}^2 + \sum_{j=1}^p \beta_{0j}\sigma_{t-j}^2$, where $(\eta_t)$ is i.i.d. with $\mathbb{E}\eta_t^2 = 1$, $\eta_t^2$ nondegenerate, and $\theta_0 = (\omega_0, \alpha_0, \beta_0)$ lies in the interior of a compact set $\Theta \subseteq (0, \infty) \times [0, \infty)^{p+q}$ whose elements satisfy $\sum_j \beta_j < 1$. Assume $(\epsilon_t)$ is the strictly stationary solution (top Lyapunov exponent negative), that the polynomials $\sum \alpha_{0i} z^i$ and $1 - \sum \beta_{0j} z^j$ have no common root with $\sum_i \alpha_{0i} \ne 0$ and $\alpha_{0q} + \beta_{0p} \ne 0$, and that $\kappa_\eta = \mathbb{E}\eta_t^4 < \infty$. Let $\hat\theta_n$ minimize $\sum_{t=1}^n \bigl(\epsilon_t^2/\tilde\sigma_t^2(\theta) + \log\tilde\sigma_t^2(\theta)\bigr)$ over $\Theta$, with $\tilde\sigma_t^2$ computed from fixed initial values. Then $\hat\theta_n \to \theta_0$ almost surely and

$$
\sqrt{n}\,(\hat\theta_n - \theta_0) \rightsquigarrow N\bigl(0, (\kappa_\eta - 1) J^{-1}\bigr), \qquad J = \mathbb{E}\Bigl[ \frac{\partial \log\sigma_t^2(\theta_0)}{\partial\theta} \frac{\partial \log\sigma_t^2(\theta_0)}{\partial\theta^\top} \Bigr].
$$

## Expansion

The node needs: existence and uniqueness of the strictly stationary solution via the Lyapunov exponent; the ARCH($\infty$) representation of $\sigma_t^2(\theta)$ with geometrically decaying coefficients uniformly on $\Theta$; asymptotic irrelevance of initial values; identifiability of $\theta_0$ from the no-common-root conditions; a uniform ergodic theorem for the quasi-likelihood giving consistency; finiteness of moments of the score and Hessian ratios (which do not require moments of $\epsilon_t$ because they are ratios); and the martingale central limit theorem for the score, whose conditional variance is $(\kappa_\eta - 1)J$.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md)

## Sources

- C. Francq and J.-M. Zakoian, "Maximum likelihood estimation of pure GARCH and ARMA-GARCH processes", *Bernoulli*, 2004, Theorems 2.1 and 2.2, <https://doi.org/10.3150/bj/1093265632>.
- I. Berkes, L. Horvath and P. Kokoszka, "GARCH processes: structure and estimation", *Bernoulli*, 2003, Section 5, <https://doi.org/10.3150/bj/1068128975>.
