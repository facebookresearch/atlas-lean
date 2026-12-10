# Wald test for the joint negative binomial parameter

Consider negative binomial regression
with joint parameter $p = (\beta, \theta)$, coefficients $\beta \in \mathbb{R}^\kappa$ ($\kappa$
finite) and shape $\theta$: an observation $z = (x, y)$ (covariate row $x$, count $y$) has density
$f_p(z) = \mathrm{NB}(y; \theta, e^{x^\top\beta})$, with closed-form score $s_p(z)$ and observed
information $J_p(z)$. Let $z_i = (x_i, y_i)$ be mutually independent observations on a probability
space with law $f_{p_0}\,\nu$ for a reference measure $\nu$ (negative binomial regression when
$\nu = \mu_X \otimes$ counting measure) and true shape $\theta_0 > 0$, and let $I(p_0)$ be the
Fisher information. Assume, for some $0 < \delta \le \theta_0$:
$\|J_p(z) - J_{p_0}(z)\| \le M(z)\|p - p_0\|$ on $B(p_0, \delta)$ for a measurable integrable $M$;
$s_{p_0}$ is square integrable with mean zero; and $J_{p_0}$ is integrable with mean $I(p_0)$. Let
$\hat p_n$ be almost everywhere measurable, consistent for $p_0$, and solve
$\sum_{i\lt n}s_{\hat p_n}(z_i) = 0$ with probability tending to one. Assume moreover $I(p_0)$ is
positive definite, and let $\hat I_n$ be almost everywhere measurable estimators converging to
$I(p_0)$ in probability. Then $n\langle\hat I_n(\hat p_n - p_0), \hat p_n - p_0\rangle$ converges in
distribution to the chi-square law with $|\kappa| + 1$ degrees of freedom ($|\kappa|$ coefficients
plus the shape).
