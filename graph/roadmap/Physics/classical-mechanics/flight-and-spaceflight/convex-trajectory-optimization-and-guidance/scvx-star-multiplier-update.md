# Multiplier update from nonlinear residuals in SCvx*

**Definition (Oguri, §III-C, steps 2–3 and Algorithm 1, lines 5–15).** Let $n$ be the decision dimension and $m$ and $q$ the numbers of equality and inequality residuals to be penalized. Let $C\subseteq\mathbb{R}^n$ be the convex set defined by the affine equalities and convex inequalities retained in the subproblem. For the step described here, assume the current reference $\bar z$ belongs to $C$ and the trust-region radius $r$ is positive. Let $f_0:\mathbb{R}^n\to\mathbb{R}$ be the differentiable strictly convex objective. Write $g:\mathbb{R}^n\to\mathbb{R}^m$ and $h:\mathbb{R}^n\to\mathbb{R}^q$ for the differentiable residual maps of the constraints $g(z)=0$ and $h(z)\le 0$ to be linearized and relaxed. Let $\lambda\in\mathbb{R}^m$ and $\mu\in\mathbb{R}_{\ge 0}^q$ be their respective multiplier vectors and $w>0$ the current penalty weight. With $[\cdot]_+$ denoting the componentwise maximum with zero, the nonlinear augmented-Lagrangian merit is

$$
J(z)=f_0(z)+\lambda^\top g(z)+\frac{w}{2}\|g(z)\|_2^2+\mu^\top [h(z)]_+ + \frac{w}{2}\|[h(z)]_+\|_2^2.
$$

Use the [linearized trust-region subproblem](scvx-star-nonnegative-predicted-decrease.md) at $\bar z$. For $u=g,h$, write $\tilde u(z)=u(\bar z)+Du(\bar z)(z-\bar z)$, where $Du(\bar z)$ is the derivative at the reference. The subproblem minimizes $L(z,\xi,\zeta)$, obtained from $J(z)$ by replacing $g(z)$ and $h(z)$ with slacks $\xi\in\mathbb{R}^m$ and $\zeta\in\mathbb{R}^q$, respectively. Its constraints are $z\in C$, $\|z-\bar z\|_\infty\le r$, $\tilde g(z)=\xi$, $\tilde h(z)\le\zeta$, and $\zeta\ge 0$.

Let $(z_*,\xi_*,\zeta_*)$ solve that subproblem, with primal trial point $z_*$. The actual decrease is $\Delta J=J(\bar z)-J(z_*)$. All evaluations use the same current $\lambda,\mu,w$. Under the hypotheses above, the predicted-decrease lemma gives $\Delta L=J(\bar z)-L(z_*,\xi_*,\zeta_*)\ge 0$. Set $\rho=1$ if $\Delta L=0$ and $\rho=\Delta J/\Delta L$ otherwise. The trial step is accepted if and only if $\rho\ge\rho_0$, where $\rho_0\in(0,1)$ is a fixed threshold.

For the current update tolerance $\delta\in[0,\infty]$, SCvx* updates the parameters if the trial step is accepted and $|\Delta J|<\delta$. The inequality is strict, so there is no update at $\delta=0$. When the strict update test passes, with a fixed factor $\beta>1$, the new parameters are

$$
\lambda^+=\lambda+w g(z_*),\qquad
\mu^+=[\mu+w h(z_*)]_+,\qquad
w^+=\beta w.
$$

Otherwise all three parameters remain unchanged. The projection acts on the updated inequality multiplier, not on the inequality residual before addition. Both residuals in the update are evaluated in the nonlinear constraints rather than taken from the affine model's slack variables.

## Depends on

- [Nonnegative predicted decrease in the SCvx* subproblem](scvx-star-nonnegative-predicted-decrease.md)

## Sources

- K. Oguri, *Successive convexification with feasibility guarantee via augmented Lagrangian for non-convex optimal control problems*, IEEE CDC (2023), 3296–3302, [doi:10.1109/CDC49753.2023.10383462](https://doi.org/10.1109/CDC49753.2023.10383462). [arXiv:2304.14564v3](https://arxiv.org/pdf/2304.14564v3), PDF pp. 2–4, §II-A, Problems 1–2; §II-B, Eqs. (3a)–(3c); §III-A, Eq. (4) and Problem 3; §III-B, Eqs. (6)–(7), Eq. (10), and Problem 4; §III, Algorithm 1, lines 1 and 5–15; §III-C, Eqs. (12)–(15) and the residual substitution in step 3; §IV-A, Lemma 3.
