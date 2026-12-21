# Second-order cone program transcription of convexified spacecraft guidance

The discrete second-order cone program (SOCP) transcription of convexified spacecraft guidance is defined on a uniform grid $0 = t_0 < \dots < t_N = t_f$ via zero-order-hold linear dynamics and Lorentz-cone thrust, velocity, and glide-slope constraints.

Given a time horizon $t_f > 0$ and step count $N \ge 1$ ($\Delta t = t_f / N$), discretize the linearized powered descent or Clohessy–Wiltshire rendezvous dynamics $\dot x = Ax + Bu + w$ using exact zero-order-hold (ZOH) integration over each interval $[t_k, t_{k+1}]$ ($k = 0, \dots, N-1$):

$$
x_{k+1} = A_d x_k + B_d u_k + w_d, \qquad A_d = e^{A\Delta t}, \quad B_d = \int_0^{\Delta t} e^{A s} B\,ds, \quad w_d = \int_0^{\Delta t} e^{A s} w\,ds,
$$

together with the log-mass recursion $z_{k+1} = z_k - \alpha\Delta t\,\sigma_k$.

The **discrete SOCP spacecraft guidance problem** optimizes the stacked decision vector $\xi = (x_0, \dots, x_N, z_0, \dots, z_N, u_0, \dots, u_{N-1}, \sigma_0, \dots, \sigma_{N-1})$ to minimize the linear fuel objective $\Delta t \sum_{k=0}^{N-1} \sigma_k$ subject to:

1. **Affine equality constraints:** initial and terminal states $x_0 = \bar x_0$, $x_N = \bar x_f$, $z_0 = \ln m_0$, and the $N$ dynamics recursions.
2. **Second-order (Lorentz) cone constraints** at every node $k$ (with glide-slope horizontal projection $E = [e_2^\top;\; e_3^\top]$ and slope vector $c = e_1 / \tan\gamma_{\mathrm{gs}}$ for $\gamma_{\mathrm{gs}} \in (0, \pi/2)$):

$$
(u_k, \sigma_k) \in \mathcal{Q}^{4} = \{(u, \sigma) \in \mathbb{R}^3 \times \mathbb{R} : \|u\|_2 \le \sigma\}, \qquad \|E(r_k - r_f)\|_2 \le c^\top (r_k - r_f), \qquad \|v_k\|_2 \le v_{\max}.
$$

3. **Linear and rotated-second-order-cone inequalities:** thrust pointing $\hat n^\top u_k \ge \sigma_k \cos\theta_{\max}$, dry-mass floor $z_k \ge \ln m_{\mathrm{dry}}$, and the conservative convex log-mass thrust-bound inequalities in $(z_k, \sigma_k)$.

Because every constraint is affine or membership in a finite product of Lorentz cones $\mathcal{Q}^{d_j}$, the program is a standard finite-dimensional SOCP; whenever a strictly feasible trajectory exists (Slater's condition), strong conic duality holds with zero duality gap.

## Depends on

- [Weak duality and strong duality for conic programs](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)
- [Strong duality under Slater's condition](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/dual-value-eq-primal-value-of-slater.md)
- [Log-mass change of variables for variable-mass powered descent dynamics](log-mass-change-of-variables-for-powered-descent.md)
- [Convex relaxation of lower-bounded thrust and pointing constraints](relaxed-convex-powered-descent-control-problem.md)

## Proof depends on

- [Weak duality and strong duality for conic programs](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/conic-duality.md)
- [Strong duality under Slater's condition](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/lagrange-duality/dual-value-eq-primal-value-of-slater.md)

## Sources

- B. Açıkmeşe and S. R. Ploen, *Convex programming approach to powered descent guidance for Mars landing*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1353–1366, [doi:10.2514/1.27553](https://doi.org/10.2514/1.27553), Section IV (Discrete-time SOCP formulation).
- M. S. Lobo, L. Vandenberghe, S. Boyd, and H. Lebret, *Applications of second-order cone programming*, Linear Algebra and its Applications 284(1–3) (1998), 193–228, [doi:10.1016/S0024-3795(98)10032-0](https://doi.org/10.1016/S0024-3795(98)10032-0), Sections 2–3 (SOCP duality and interior-point complexity).
