# Log-mass change of variables for variable-mass powered descent dynamics

Setting $z = \ln m$, $u = T/m$, and $\sigma = \Gamma/m$ converts the nonlinear variable-mass powered descent dynamics into the linear system $\dot r = v$, $\dot v = g + u$, $\dot z = -\alpha\sigma$ and replaces final-mass maximization by minimizing $\int_0^{t_f} \sigma(t)\,dt$.

Consider the variable-mass powered descent dynamics $\dot r = v$, $\dot v = g + T/m$, $\dot m = -\alpha \Gamma$ on $[0, t_f]$ with positive mass $m(t) \ge m_{\mathrm{dry}} > 0$, $\alpha > 0$, unit pointing reference $\hat n \in S^2$, $\theta_{\max} \in (0, \pi]$, and slack thrust magnitude $\Gamma(t)$ satisfying $\|T(t)\|_2 \le \Gamma(t)$, $\hat n^\top T(t) \ge \Gamma(t)\cos\theta_{\max}$, and $0 < \rho_1 \le \Gamma(t) \le \rho_2$. Define the transformed variables

$$
z(t) = \ln m(t), \qquad u(t) = \frac{T(t)}{m(t)} \in \mathbb{R}^3, \qquad \sigma(t) = \frac{\Gamma(t)}{m(t)} \in \mathbb{R}.
$$

**Theorem (Exact linearization and conservative convex bounds).**
1. **Linear dynamics and objective equivalence.** The bijection $(m, T, \Gamma) \leftrightarrow (z, u, \sigma)$ maps the dynamics onto the linear time-invariant system

$$
\dot r = v, \qquad \dot v = g + u, \qquad \dot z = -\alpha \sigma,
$$

with $z(0) = \ln m_0$, dry-mass bound $z(t) \ge \ln m_{\mathrm{dry}}$, and objective equivalence: maximizing $m(t_f) = m_0 \exp(-\alpha \int_0^{t_f}\sigma(t)\,dt)$ is strictly equivalent to minimizing the linear functional $\int_0^{t_f}\sigma(t)\,dt$.
2. **Transformed cone and thrust bounds.** The control constraints become the exact second-order cone and linear pointing inequalities

$$
\|u(t)\|_2 \le \sigma(t), \qquad \hat n^\top u(t) \ge \sigma(t)\cos\theta_{\max},
$$

together with the mass-coupled thrust bounds $\rho_1 e^{-z(t)} \le \sigma(t) \le \rho_2 e^{-z(t)}$.
3. **Conservative convex envelope.** Letting $z_0(t) = \ln(m_0 - \alpha\rho_2 t)$ (valid for $m_0 - \alpha\rho_2 t > 0$) and $z_1(t) = \ln(m_0 - \alpha\rho_1 t)$ be the exact lower and upper bounds on $z(t)$, the convex constraint

$$
\rho_1 e^{-z_0(t)}\Bigl(1 - (z(t) - z_0(t)) + \frac{1}{2}(z(t) - z_0(t))^2\Bigr) \le \sigma(t) \le \rho_2 e^{-z_0(t)}\bigl(1 - (z(t) - z_0(t))\bigr)
$$

is a convex inner approximation (for the upper bound, since $e^{-z}$ is convex, its tangent line at $z_0$ lies below $e^{-z}$; for the lower bound, since $e^{-s} \le 1 - s + \frac{1}{2}s^2$ for all $s \ge 0$ and $z(t) - z_0(t) \ge 0$, the quadratic upper bound lies above $e^{-z(t)}$), ensuring every solution of the approximated bounds satisfies $\rho_1 e^{-z(t)} \le \sigma(t) \le \rho_2 e^{-z(t)}$.

**Proof.** Differentiating $z(t) = \ln m(t)$ yields $\dot z = \dot m / m = -\alpha \Gamma / m = -\alpha \sigma$, and $\dot v = g + T/m = g + u$. Dividing $\|T\|_2 \le \Gamma$, $\hat n^\top T \ge \Gamma \cos\theta_{\max}$, and $\rho_1 \le \Gamma \le \rho_2$ by $m(t) = e^{z(t)} > 0$ yields the exact transformed constraints. Integrating $\rho_1 \le \Gamma(t) \le \rho_2$ in $\dot m = -\alpha \Gamma$ yields $m_0 - \alpha\rho_2 t \le m(t) \le m_0 - \alpha\rho_1 t$, hence $z(t) \ge z_0(t)$. Writing $s = z(t) - z_0(t) \ge 0$, Taylor's theorem with Lagrange remainder for $e^{-s}$ gives $1 - s \le e^{-s} \le 1 - s + \frac{1}{2}s^2$ for all $s \ge 0$; multiplying by $\rho_2 e^{-z_0}$ and $\rho_1 e^{-z_0}$ establishes the inner conservative convex bounds.

## Depends on

- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Nonconvex minimum-fuel powered descent guidance problem](powered-descent-minimum-fuel-guidance-problem.md)

## Proof depends on

- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Nonconvex minimum-fuel powered descent guidance problem](powered-descent-minimum-fuel-guidance-problem.md)

## Sources

- B. Açıkmeşe and S. R. Ploen, *Convex programming approach to powered descent guidance for Mars landing*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1353–1366, [doi:10.2514/1.27553](https://doi.org/10.2514/1.27553), Section III.B, Lemma 2 (Change of variables and convex thrust bounds).
- B. Açıkmeşe, J. M. Carson, and L. Blackmore, *Lossless convexification of nonconvex control bound and pointing constraints of the soft landing optimal control problem*, IEEE Transactions on Control Systems Technology 21(6) (2013), 2104–2113, [doi:10.1109/TCST.2012.2237346](https://doi.org/10.1109/TCST.2012.2237346), Section III.
