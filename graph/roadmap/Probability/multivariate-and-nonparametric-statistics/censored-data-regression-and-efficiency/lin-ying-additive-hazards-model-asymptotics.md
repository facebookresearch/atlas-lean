# Asymptotics of the additive hazards model

In the additive hazards model, where covariates shift the hazard additively, the regression parameter has an explicit estimating-equation estimator that is consistent and asymptotically normal, along with a Gaussian-process limit for the baseline estimator.

**Theorem (Lin–Ying).** Let $(X_i, \Delta_i, Z_i)$, $i = 1, \dots, n$, be i.i.d., where $X_i = \min(T_i, C_i)$ is a right-censored event time with $\Delta_i = \mathbf{1}\{T_i \le C_i\}$, $Z_i \in \mathbb{R}^p$ is a bounded time-fixed covariate, $C_i$ is conditionally independent of $T_i$ given $Z_i$, and $T_i$ has conditional hazard $\lambda_0(t) + \beta^\top Z_i$ given $Z_i$, with $\lambda_0$ an unknown baseline hazard with $\Lambda_0(\tau) = \int_0^\tau \lambda_0 < \infty$. Let $N_i(t) = \mathbf{1}\{X_i \le t, \Delta_i = 1\}$ and $Y_i(t) = \mathbf{1}\{X_i \ge t\}$ (no delayed entry, so $Y_i$ is nonincreasing), and assume $\mathbb{P}(X_1 \ge \tau) > 0$, so that $\mathbb{E}Y_1(t) \ge \mathbb{P}(X_1 \ge \tau) > 0$ for all $t \in [0, \tau]$. Define $e(t) = \mathbb{E}[Y_1(t)Z_1]/\mathbb{E}[Y_1(t)]$, and, with $R(t) = \sum_j Y_j(t)$,

$$
\bar Z(t) = \begin{cases} R(t)^{-1}\sum_j Y_j(t)Z_j, & R(t) > 0, \\ 0, & R(t) = 0, \end{cases} \qquad A_n = \frac1n\sum_{i=1}^n\int_0^\tau Y_i(t)\bigl(Z_i - \bar Z(t)\bigr)^{\otimes 2}dt .
$$

Let $\hat\beta = A_n^{-1}\, n^{-1}\sum_i\int_0^\tau (Z_i - \bar Z(t))\, dN_i(t)$ when $A_n$ is nonsingular and $\hat\beta = 0$ otherwise, and $\hat\Lambda_0(t) = \int_0^t J(s)\bigl(\sum_i dN_i(s) - \sum_i Y_i(s)\hat\beta^\top Z_i\, ds\bigr)$ for $t \in [0, \tau]$, where $J(s) = R(s)^{-1}$ if $R(s) > 0$ and $J(s) = 0$ if $R(s) = 0$ (so the integrand is zero whenever nobody is at risk). Assume $A = \mathbb{E}\int_0^\tau Y_1(t)(Z_1 - e(t))^{\otimes 2}dt$ is nonsingular. Then the events $\{R(\tau) = 0\}$ and $\{A_n \text{ singular}\}$ have probability tending to zero,

$$
\sqrt n(\hat\beta - \beta) \rightsquigarrow N\bigl(0, A^{-1}BA^{-1}\bigr), \qquad B = \mathbb{E}\int_0^\tau \bigl(Z_1 - e(t)\bigr)^{\otimes 2}\, dN_1(t),
$$

and $\sqrt n(\hat\Lambda_0 - \Lambda_0)$ converges in distribution in the Skorokhod space $D[0, \tau]$ to a mean-zero Gaussian process with continuous sample paths (equivalently, since the limit is continuous, uniformly in the sense of outer-probability weak convergence in $\ell^\infty([0, \tau])$).

## Expansion

The node needs: the counting-process martingales $M_i(t) = N_i(t) - \int_0^t Y_i(s)(\lambda_0(s) + \beta^\top Z_i)\,ds$; the identity $\sum_i\int(Z_i - \bar Z)\,dN_i = \sum_i\int(Z_i - \bar Z)\,dM_i + \sum_i\int Y_i(Z_i - \bar Z)^{\otimes 2}dt\,\beta$, in which $\lambda_0$ cancels because $\sum_i Y_i(Z_i - \bar Z) = 0$; uniform convergence of $R(t)/n$ to $\mathbb{E}Y_1(t) \ge \mathbb{P}(X_1 \ge \tau) > 0$ and of $\bar Z$ to $e$ on $[0, \tau]$ (Glivenko–Cantelli for monotone and bounded-variation processes), which also shows the zero-risk and singular-matrix events are asymptotically negligible; Rebolledo's martingale central limit theorem for $n^{-1/2}\sum_i\int(Z_i - \bar Z)dM_i$, with predictable variation converging to $B$; and the decomposition $\sqrt n(\hat\Lambda_0 - \Lambda_0)(t) = \sqrt n\int_0^t R^{-1}\sum_i dM_i - \int_0^t \bar Z^\top\, ds\,\sqrt n(\hat\beta - \beta) + o_P(1)$ uniformly, whose first term converges in $D[0,\tau]$ by Rebolledo's theorem (tightness from the martingale structure and the uniform lower bound on $R/n$) jointly with the second. Positivity of the population risk on the whole interval $[0, \tau]$, guaranteed here by the absence of delayed entry, is essential: with delayed entry the baseline is not identified on periods where nobody is at risk.

## Depends on

- [The model compensator is the unique compensator](../../nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-01/ae-forall-eq-compensator.md)

## Proof depends on

- [The model compensator is the unique compensator](../../nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-01/ae-forall-eq-compensator.md)

## Sources

- D. Y. Lin and Z. Ying, "Semiparametric analysis of the additive risk model", *Biometrika*, 1994, Theorems 1 and 2, <https://doi.org/10.1093/biomet/81.1.61>.
- P. K. Andersen, O. Borgan, R. D. Gill and N. Keiding, "Statistical Models Based on Counting Processes", *Springer*, 1993, Section VII.4, <https://doi.org/10.1007/978-1-4612-4348-9>.
