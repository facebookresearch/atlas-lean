# Efron's efficiency of the Cox partial likelihood

Cox's partial likelihood estimator is not only asymptotically normal but semiparametrically efficient: when the baseline hazard is unknown, no regular estimator of the regression coefficient has smaller asymptotic variance.

**Theorem (Efron; Begun–Hall–Huang–Wellner).** In the proportional hazards model for right-censored data, the hazard of the failure time $T$ given a covariate $Z \in \mathbb{R}^p$ is $\lambda(t \mid Z) = \lambda_0(t)e^{\beta^\top Z}$ with unknown baseline hazard $\lambda_0$, the censoring time $C$ is conditionally independent of $T$ given $Z$, and one observes $(\min(T, C), \mathbf{1}\{T \le C\}, Z)$ for $n$ i.i.d. subjects over a finite horizon $\tau$ with $\mathbb{P}(\min(T,C) \ge \tau) > 0$. Let $S^{(k)}(t, \beta) = \mathbb{E}[\mathbf{1}\{\min(T,C) \ge t\}Z^{\otimes k}e^{\beta^\top Z}]$, $e(t, \beta) = S^{(1)}/S^{(0)}$, and

$$
I(\beta) = \int_0^\tau \Bigl( \frac{S^{(2)}(t,\beta)}{S^{(0)}(t,\beta)} - e(t,\beta)^{\otimes 2} \Bigr) S^{(0)}(t, \beta)\lambda_0(t)\, dt,
$$

assumed nonsingular. Assume moreover that the covariate $Z$ is bounded, that $T$ and $C$ have continuous distributions (no ties), that $\Lambda_0(\tau) = \int_0^\tau \lambda_0 < \infty$, and that $\mathbb{P}(\min(T, C) \ge \tau) > 0$, so $S^{(0)}(t, b) > 0$ on $[0, \tau]$ for all $b$ in a neighbourhood of $\beta$ (the Andersen–Gill conditions then hold, the empirical risk-set averages converging uniformly on $[0,\tau]$ and in $b$ near $\beta$). Then the semiparametric information bound for $\beta$ equals $I(\beta)$: every regular estimator whose limit law has a covariance matrix has asymptotic covariance at least $I(\beta)^{-1}$, and the maximum partial likelihood estimator $\hat\beta$ satisfies $\sqrt{n}(\hat\beta - \beta) \rightsquigarrow N(0, I(\beta)^{-1})$, hence is efficient.

## Expansion

The node needs: the tangent space of the model, with scores for $\beta$ and for one-dimensional submodels of $\lambda_0$ of the form $\int h\, dM$ with $M$ the counting-process martingale; the efficient score as the residual of the $\beta$-score after projection onto the nuisance tangent space, computed explicitly as $\int_0^\tau (Z - e(t, \beta))\, dM(t)$; its variance $I(\beta)$ from the predictable variation of $M$; the semiparametric convolution theorem for the lower bound; and the Andersen–Gill asymptotic normality of the partial likelihood estimator, whose limit covariance coincides with $I(\beta)^{-1}$.

## Depends on

- [Cox partial likelihood](../../nonparametric-survival/cox-proportional-hazards-model/partial-likelihood.md)
- [Asymptotic normality of the Cox estimator](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-theory-of-the-cox-model/part-09/tendsto-in-distribution-cox-mple-gaussia-2.md)
- [Semiparametric convolution and efficiency bound theorem](../../../Economics/econometric-theory/semiparametric-efficiency-bounds/semiparametric-efficiency-bound-theorem.md)

## Proof depends on

- [Cox partial likelihood](../../nonparametric-survival/cox-proportional-hazards-model/partial-likelihood.md)
- [Asymptotic normality of the Cox estimator](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-theory-of-the-cox-model/part-09/tendsto-in-distribution-cox-mple-gaussia-2.md)
- [Semiparametric convolution and efficiency bound theorem](../../../Economics/econometric-theory/semiparametric-efficiency-bounds/semiparametric-efficiency-bound-theorem.md)

## Sources

- B. Efron, "The efficiency of Cox's likelihood function for censored data", *Journal of the American Statistical Association*, 1977, Sections 3 and 4, <https://doi.org/10.1080/01621459.1977.10480613>.
- P. K. Andersen, O. Borgan, R. D. Gill and N. Keiding, "Statistical Models Based on Counting Processes", *Springer*, 1993, Section VIII.4, <https://doi.org/10.1007/978-1-4612-4348-9>.
