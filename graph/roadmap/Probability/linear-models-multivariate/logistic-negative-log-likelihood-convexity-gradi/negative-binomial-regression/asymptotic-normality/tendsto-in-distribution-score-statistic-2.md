# Score test for negative binomial regression with random design

Consider negative binomial
regression with joint parameter $p = (\beta, \theta)$, coefficients $\beta$ and shape $\theta$: an
observation $z = (x, y)$ (covariate row $x$, count $y$) has density
$f_p(z) = \mathrm{NB}(y; \theta, e^{x^\top\beta})$, with closed-form score $s_p(z)$. Let $z_i$ be
mutually independent with covariates of law $\mu_X$ and counts conditionally
$\mathrm{NB}(\theta_0, e^{x_i^\top\beta_0})$, $\theta_0 > 0$, $s_{p_0}$ square integrable with mean
zero, the Fisher information $I(p_0)$ positive definite, and $\hat I_n \to I(p_0)$ in probability
(almost everywhere measurable). With $S_n = n^{-1/2}\sum_{i\lt n}s_{p_0}(z_i)$,
$\langle\hat I_n^{-1}S_n, S_n\rangle$ converges in distribution to the chi-square law with
$|\kappa| + 1$ degrees of freedom ($|\kappa|$ coefficients plus the shape).
