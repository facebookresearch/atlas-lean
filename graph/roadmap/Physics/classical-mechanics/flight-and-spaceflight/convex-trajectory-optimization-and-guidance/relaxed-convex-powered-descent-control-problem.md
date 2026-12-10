# Convex relaxation of lower-bounded thrust and pointing constraints

Introducing a scalar slack thrust variable $\sigma(t)$ relaxes the nonconvex thrust annulus $0 < \rho_1 \le \|u(t)\|_2 \le \rho_2$ and pointing constraint into the convex second-order cone $\|u(t)\|_2 \le \sigma(t)$ with linear bounds $\rho_1 \le \sigma(t) \le \rho_2$ and $\hat n^\top u(t) \ge \sigma(t)\cos\theta_{\max}$.

Consider a linear time-invariant spacecraft translation plant on $[0, t_f]$ ($t_f > 0$)

$$
\dot x(t) = A x(t) + B u(t) + w, \qquad x(0) = x_0, \quad x(t_f) = x_f,
$$

with state $x \in \mathbb{R}^n$, acceleration control $u \in \mathbb{R}^m$ ($m \ge 2$), constant drift $w \in \mathbb{R}^n$, and nonconvex control constraint set

$$
\mathcal{U}_{\mathrm{nc}} = \bigl\{u \in \mathbb{R}^m : \rho_1 \le \|u\|_2 \le \rho_2,\; \hat n^\top u \ge \|u\|_2 \cos\theta_{\max}\bigr\},
$$

where $0 < \rho_1 < \rho_2$, $\hat n \in S^{m-1}$, and $\theta_{\max} \in (0, \pi]$.

The **relaxed convex control problem** augments the control with a measurable scalar slack variable $\sigma : [0, t_f] \to \mathbb{R}$ and replaces minimizing $\int_0^{t_f} \|u(t)\|_2\,dt$ over $u(t) \in \mathcal{U}_{\mathrm{nc}}$ by minimizing the linear cost

$$
J_{\mathrm{cvx}}(u, \sigma) = \int_0^{t_f} \sigma(t)\,dt
$$

subject to the same linear dynamics, boundary conditions, convex state constraints, and the **convexified control set**

$$
\mathcal{U}_{\mathrm{cvx}} = \bigl\{(u, \sigma) \in \mathbb{R}^m \times \mathbb{R} : \|u\|_2 \le \sigma,\; \rho_1 \le \sigma \le \rho_2,\; \hat n^\top u \ge \sigma \cos\theta_{\max}\bigr\}.
$$

The set $\mathcal{U}_{\mathrm{cvx}}$ is compact and convex (an intersection of a Lorentz second-order cone and three closed half-spaces), and whenever a feasible pair $(u, \sigma)$ satisfies the boundary condition $\|u(t)\|_2 = \sigma(t)$ a.e., $u(t)$ lies in $\mathcal{U}_{\mathrm{nc}}$ and achieves identical cost $\int_0^{t_f} \|u(t)\|_2\,dt = J_{\mathrm{cvx}}(u, \sigma)$.

## Depends on

- [Nonconvex minimum-fuel powered descent guidance problem](powered-descent-minimum-fuel-guidance-problem.md)
- [Log-mass change of variables for variable-mass powered descent dynamics](log-mass-change-of-variables-for-powered-descent.md)

## Proof depends on

- [Nonconvex minimum-fuel powered descent guidance problem](powered-descent-minimum-fuel-guidance-problem.md)

## Sources

- B. Açıkmeşe and S. R. Ploen, *Convex programming approach to powered descent guidance for Mars landing*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1353–1366, [doi:10.2514/1.27553](https://doi.org/10.2514/1.27553), Section III.A (Problem 2: relaxed convex problem).
- B. Açıkmeşe and L. Blackmore, *Lossless convexification of a class of optimal control problems with non-convex control constraints*, Automatica 47(2) (2011), 341–347, [doi:10.1016/j.automatica.2010.10.037](https://doi.org/10.1016/j.automatica.2010.10.037), Section 2 (Relaxed optimal control problem).
