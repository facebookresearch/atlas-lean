# Rate of convergence of the least squares change-point estimator

When the mean of a time series shifts once by a fixed amount, the least squares estimator of the change time stays within a bounded number of observations of the truth, and its error converges to the maximizer of a two-sided random walk with negative drift.

**Theorem (Hinkley; Bai).** Let $Y_t = \mu_1 + X_t$ for $t \le k_0$ and $Y_t = \mu_2 + X_t$ for $t > k_0$, $t = 1, \dots, n$, where $k_0 = \lfloor \tau_0 n \rfloor$ with $\tau_0 \in (0,1)$, $\delta = \mu_2 - \mu_1 \ne 0$ is fixed, and $X_t = \sum_{j \ge 0} a_j \varepsilon_{t-j}$ with $\sum_j j|a_j| < \infty$, $\sum_j a_j \ne 0$, $a_0 \ne 0$, and i.i.d. $\varepsilon_t$ with mean zero, finite variance and an atomless law. Let $\hat k$ be the smallest minimizer over $1 \le k < n$ of the residual sum of squares $S(k)$ of fitting separate means to $Y_1, \dots, Y_k$ and $Y_{k+1}, \dots, Y_n$. Then $\hat k - k_0 = O_P(1)$, hence $\hat k/n = \tau_0 + O_P(n^{-1})$, and

$$
\hat k - k_0 \rightsquigarrow \operatorname*{argmax}_{j \in \mathbb{Z}} W(j), \qquad W(j) = \begin{cases} -\tfrac12 j\delta^2 - \delta\sum_{t=1}^{j} \xi_t, & j > 0, \\ 0, & j = 0, \\ -\tfrac12 |j|\delta^2 + \delta\sum_{t=j+1}^{0} \xi_t, & j < 0, \end{cases}
$$

where $(\xi_t)_{t \in \mathbb{Z}}$ is a single two-sided stationary copy of the noise process $(X_t)$, so the two sides of the break are joined (and correlated through the dependence of the noise). The maximizer of $W$ exists and is almost surely unique.

## Expansion

The node needs: the decomposition of $S(k) - S(k_0)$; for $j = k - k_0 > 0$ the observations $Y_t$, $k_0 < t \le k$, are fitted with (approximately) the pre-change mean, and each contributes $(\delta + X_t)^2 - X_t^2 = \delta^2 + 2\delta X_t$, so $-\tfrac12(S(k) - S(k_0)) \approx -\tfrac12 j\delta^2 - \delta\sum_{t=k_0+1}^{k} X_t$, and symmetrically for $j < 0$ with $+\delta$; Hájek–Rényi type maximal inequalities for partial sums of linear processes, showing the linear drift dominates the noise for $|k - k_0| > M$ and giving $O_P(1)$; consistency of the segment means; and convergence of the localized criterion on bounded sets of $j$ to $W$ by stationarity, followed by an argmax argument on $\mathbb{Z}$. Uniqueness: $W(j) \to -\infty$ by the law of large numbers, and $W(j) - W(j')$ for $j \ne j'$ is a constant plus a linear combination of innovations in which the most recent one has coefficient $\pm\delta a_0 \ne 0$, hence atomless.

## Depends on

- [Loss](../../sign-constrained-change-point-estimation/loss.md)

## Proof depends on

- [Loss](../../sign-constrained-change-point-estimation/loss.md)
- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- J. Bai, "Least squares estimation of a shift in linear processes", *Journal of Time Series Analysis*, 1994, Propositions 1 and 2, <https://doi.org/10.1111/j.1467-9892.1994.tb00204.x>.
- D. V. Hinkley, "Inference about the change-point in a sequence of random variables", *Biometrika*, 1970, Section 3, <https://doi.org/10.1093/biomet/57.1.1>.
