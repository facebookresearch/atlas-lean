# Unbiasedness of the count generalized estimating equation

For clusters $z = (x, y)$ with
covariate vectors $x_t \in E$ (a finite-dimensional real inner product space) and counts $y_t$ over
finitely many occasions $t$, let $\mu_t(\beta) = e^{\langle x_t, \beta\rangle}$,
$v(m) = m + \alpha m^2$ the negative binomial working variance with dispersion $\alpha \ge 0$,
$w_t = v(\mu_t)^{-1/2}$ and $Q$ an inverse working correlation matrix; the count GEE score is
$\psi(\beta; z) = \sum_{s,t}Q_{st}w_sw_t\mu_s(y_t - \mu_t)x_s$ and the model-based information is
$\mathcal I(\beta; x) = \sum_{s,t}Q_{st}w_sw_t\mu_s\mu_t\,x_sx_t^\top$. Let clusters have law
$\mu_x \otimes \kappa$ (covariates of an s-finite law $\mu_x$, counts from a Markov kernel $\kappa$)
with correct log-link conditional mean at $\beta_0$: $\int y_t\,d\kappa(x) = \mu_t(\beta_0)$ for
almost every $x$. If $\psi(\beta_0; \cdot)$ is integrable, then $\mathbb{E}[\psi(\beta_0; z)] = 0$
for every dispersion $\alpha$ and every inverse working correlation $Q$.
