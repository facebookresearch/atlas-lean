# Asymptotic normality of the GARCH quasi-maximum likelihood estimator

**Planned theorem (attributed to Francq–Zakoïan and Berkes–Horváth–Kokoszka).** Fix integers $p,q\ge 1$, with $p$ variance lags and $q$ observation lags. Let $\epsilon_t = \sigma_t \eta_t$ with $\sigma_t^2 = \omega_0 + \sum_{i=1}^q \alpha_{0i}\epsilon_{t-i}^2 + \sum_{j=1}^p \beta_{0j}\sigma_{t-j}^2$, where $(\eta_t)$ is i.i.d. with $\mathbb{E}\eta_t^2 = 1$, $\eta_t^2$ nondegenerate, and $\theta_0 = (\omega_0, \alpha_0, \beta_0)$ lies in the interior of a compact set $\Theta \subseteq (0, \infty) \times [0, \infty)^{p+q}$ whose elements satisfy $\sum_j \beta_j < 1$. Assume $(\epsilon_t)$ is the strictly stationary solution (top Lyapunov exponent negative), that the polynomials $\sum \alpha_{0i} z^i$ and $1 - \sum \beta_{0j} z^j$ have no common root with $\sum_i \alpha_{0i} \ne 0$ and $\alpha_{0q} + \beta_{0p} \ne 0$, and that $\kappa_\eta = \mathbb{E}\eta_t^4 < \infty$.

**Stationary filter.** For $\theta=(\omega,\alpha_1,\ldots,\alpha_q,\beta_1,\ldots,\beta_p)\in\Theta$, use the stationary infinite-past filter $h_t(\theta)=\sigma_t^2(\theta)$ driven by the observed sequence:

$$
h_t(\theta)=\omega+\sum_{i=1}^q\alpha_i\epsilon_{t-i}^2+\sum_{j=1}^p\beta_j h_{t-j}(\theta),\qquad t\in\mathbb Z.
$$

Assume the filter is a finite positive stationary solution measurable with respect to the past observations, that $h_t(\theta_0)=\sigma_t^2$ almost surely, and that the chosen version is almost surely differentiable in $\theta$ at $\theta_0$. In the column gradient

$$
D_t=\left.\nabla_\theta\log h_t(\theta)\right|_{\theta=\theta_0},\qquad J=\mathbb E[D_tD_t^\top],
$$

hold the entire observation sequence $(\epsilon_s)_{s\in\mathbb Z}$ fixed as $\theta$ varies, not the innovations.

**Initialized filter and estimator.** Fix finite deterministic presample values $x_{1-q},\ldots,x_0\in\mathbb R$ and $v_{1-p},\ldots,v_0>0$ that do not depend on $n$ or $\theta$. Set $x_t=\epsilon_t$ for $t\ge 1$ and $\tilde h_t(\theta)=v_t$ for $1-p\le t\le 0$. For $t\ge 1$ define

$$
\tilde h_t(\theta)=\omega+\sum_{i=1}^q\alpha_i x_{t-i}^2+\sum_{j=1}^p\beta_j\tilde h_{t-j}(\theta).
$$

For each $n\ge 1$, let $\hat\theta_n$ be a $\Theta$-valued Borel measurable function of $(\epsilon_1,\ldots,\epsilon_n)$ minimizing

$$
\sum_{t=1}^n\left(\frac{\epsilon_t^2}{\tilde h_t(\theta)}+\log\tilde h_t(\theta)\right)
$$

over $\Theta$. The target is strong consistency and asymptotic normality without a moment assumption on the observed process:

$$
\hat\theta_n\longrightarrow\theta_0\quad\text{almost surely},\qquad
\sqrt n\,(\hat\theta_n-\theta_0)\rightsquigarrow N\bigl(0,(\kappa_\eta-1)J^{-1}\bigr).
$$

## Depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Multivariate normal distribution](../../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Inverse of a square matrix](../../../../LinearAlgebra/matrix-algebra/invertible-matrices/inv.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [A logarithmic moment and exponentially weighted random series](../../../laws-of-large-numbers/log-moment-and-exponentially-weighted-random-series.md): for convergence of the infinite-past filter once the logarithmic moment and geometric coefficient bounds have been established.
- [Martingale CLT under the conditional-variance normalization](../../../central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md): for scalar projections of the score after verifying conditional variance convergence and the Lindeberg condition.
- [Cramér–Wold device](../../../convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md): to pass from the projections to a vector limit.

## Expansion

First specify the stationary solution and its dependence on the past. Establish a finite logarithmic moment for the squared observations. For the infinite ARCH representation, derive the coefficient generating function, bound its coefficients geometrically uniformly over $\Theta$, and identify the resulting series with the stationary variance filter. Compare this filter with the recursion started at the prescribed initial values.

Prove identifiability from the polynomial assumptions and establish the uniform convergence needed for consistency. Control the initialization error also for derivatives, bound the score and Hessian ratios, and prove nonsingularity of $J$. Check the predictable quadratic variation and the conditional Lindeberg condition for each score projection. Establish convergence of the Hessian in a neighborhood of $\theta_0$ before passing to the estimator limit.

## Sources

- C. Francq and J.-M. Zakoian, "Maximum likelihood estimation of pure GARCH and ARMA-GARCH processes", *Bernoulli*, 2004, Theorems 2.1 and 2.2, <https://doi.org/10.3150/bj/1093265632> (not read; unverified).
- I. Berkes, L. Horvath and P. Kokoszka, "GARCH processes: structure and estimation", *Bernoulli*, 2003, Section 5, <https://doi.org/10.3150/bj/1068128975> (not read; unverified).
- D. Straumann and T. Mikosch, [*Quasi-maximum-likelihood estimation in conditionally heteroscedastic time series: A stochastic recurrence equations approach*](https://arxiv.org/pdf/math/0702692v1), IMS electronic reprint, arXiv:math/0702692v1 (2007), §5.2, Lemma 5.2, (5.5)–(5.8), pp. 30–32, for the filter step in the asymmetric model, and §2.1, Lemma 2.1, pp. 5–6, for the series estimate.
- D. Straumann and T. Mikosch, *Quasi-maximum-likelihood estimation in conditionally heteroscedastic time series: A stochastic recurrence equations approach*, The Annals of Statistics 34(5) (2006), pp. 2449–2495, DOI 10.1214/009053606000000803 (not read; unverified).
