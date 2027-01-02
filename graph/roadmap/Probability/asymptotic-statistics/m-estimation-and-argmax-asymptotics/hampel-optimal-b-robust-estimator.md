# Hampel's optimal B-robust estimator

If the influence function of an estimator must stay below a bound $b$ in absolute value, the asymptotic variance at the model is minimized by clipping the centred score, as long as the bound is strictly feasible.

**Theorem (Hampel's optimality).** Let $\{F_\theta : \theta \in \Theta\}$, $\Theta \subseteq \mathbb{R}$ open, be a regular parametric family with score $s_\theta$ and Fisher information $0 < I(\theta) < \infty$, and fix $\theta$. For a score $\psi \in L^2(F_\theta)$ with $\int \psi \, dF_\theta = 0$ and $\int \psi s_\theta\, dF_\theta \ne 0$, define a candidate normalized influence function by $\operatorname{IF} = \psi / \int \psi s_\theta\, dF_\theta$, so that $\int \operatorname{IF}\, dF_\theta = 0$ and $\int \operatorname{IF}\, s_\theta\, dF_\theta = 1$, with the asymptotic variance $\int \operatorname{IF}^2\, dF_\theta$. (An M-estimator with score $\psi$ need not have this influence function without further conditions on how the score depends on the parameter.) Let

$$
b_{\min} = \inf\Bigl\{ \operatorname*{ess\,sup} |\operatorname{IF}| : \operatorname{IF} \in L^2(F_\theta),\ \int \operatorname{IF}\, dF_\theta = 0,\ \int \operatorname{IF}\, s_\theta\, dF_\theta = 1 \Bigr\}.
$$

For every $b > b_{\min}$ there are constants $a \in \mathbb{R}$ and $c \in (0, \infty]$ such that, with

$$
\psi_b(x) = \max\bigl(-c,\ \min\bigl(c,\ s_\theta(x) - a\bigr)\bigr),
$$

$\int \psi_b\, dF_\theta = 0$ and $\operatorname*{ess\,sup}|\psi_b| / \int \psi_b s_\theta\, dF_\theta \le b$, with equality unless $c = \infty$ (inactive bound, in which case $\psi_b = s_\theta$). The normalized influence function of $\psi_b$ minimizes the asymptotic variance among all normalized influence functions with $\operatorname*{ess\,sup}|\operatorname{IF}| \le b$, and the minimizer is unique up to $F_\theta$-null sets.

## Expansion

Formalization takes place in $L^2(F_\theta)$: minimize the strictly convex functional $\|\operatorname{IF}\|_2^2$ over the convex set $\mathcal{B}_b = \{|\operatorname{IF}| \le b \text{ a.e.}\}$ subject to the two linear moment constraints $\int\operatorname{IF}\,dF_\theta = 0$, $\int\operatorname{IF}\,s_\theta\,dF_\theta = 1$. The box may have interior for finite support, but need not have interior in general. The argument uses the finite-dimensional moment map $M(\operatorname{IF}) = (\int\operatorname{IF}\,dF_\theta, \int\operatorname{IF}\,s_\theta\,dF_\theta) \in \mathbb{R}^2$ instead: strict feasibility ($b > b_{\min}$) means $(0, 1)$ lies in the interior of the convex set $M(\mathcal{B}_b)$, which is Slater's condition for this problem with finitely many constraints. Hence Lagrange multipliers $(\lambda_0, \lambda_1)$ exist with zero duality gap, and the minimizer of the Lagrangian $\int(\operatorname{IF}^2 - 2\operatorname{IF}(\lambda_1 s_\theta + \lambda_0))\,dF_\theta$ over $\mathcal{B}_b$ is obtained pointwise by projecting $\lambda_1 s_\theta + \lambda_0$ onto $[-b, b]$, which is a positive multiple of $\psi_b$ for suitable $(a, c)$. Uniqueness holds for the normalized influence function (strict convexity of the norm on the convex feasible set), not necessarily for the clipping constants when the bound is inactive. At the endpoint $b = b_{\min}$ the minimizer can be a pure sign function (for example $2\operatorname{sgn}(s_\theta)$ when $s_\theta$ is uniform on $(-1, 1)$), which is not a finite clip; this case is excluded.

## Depends on

- [Asymptotic normality of M-estimators under Lipschitz criteria](asymptotic-normality-of-m-estimators-under-lipschitz-criteria.md)

## Proof depends on

- [Asymptotic normality of M-estimators under Lipschitz criteria](asymptotic-normality-of-m-estimators-under-lipschitz-criteria.md)
- [Huber's minimax M-estimator of location](huber-minimax-m-estimator-of-location.md)

## Sources

- F. R. Hampel, "The influence curve and its role in robust estimation", *Journal of the American Statistical Association*, 1974, Section 5, <https://doi.org/10.1080/01621459.1974.10482962>.
- F. R. Hampel, E. M. Ronchetti, P. J. Rousseeuw and W. A. Stahel, "Robust Statistics: The Approach Based on Influence Functions", *Wiley*, 1986, Section 2.4, <https://doi.org/10.1002/9781118186435>.
