# Penalized sequential convex programming for proximity operations with nonconvex keep-out constraints

Augmenting trust-region sequential convex programming with exact penalty terms on linearized nonconvex inequality constraints (keep-out ellipsoids and attitude keep-out cones) and virtual controls preserves subproblem feasibility and yields subsequential convergence to KKT points of the proximity-operations guidance problem.

Consider a transcribed spacecraft proximity-operations or 6-DOF docking guidance program minimizing a smooth convex cost $J_0(z)$ over $z \in \mathcal{C}$ (compact convex state/control set including docking corridor and thrust SOCP cones) subject to smooth nonlinear dynamics defects $h(z) = 0$ ($h : \mathbb{R}^d \to \mathbb{R}^{p}$) and smooth nonconvex state inequality constraints $s(z) \le 0$ ($s : \mathbb{R}^d \to \mathbb{R}^{r}$, encompassing ellipsoidal keep-out zones $g_{\mathrm{koz}}(r_k) \le 0$ and quaternion keep-out cones $q_k^\top M q_k \le 0$).

Introduce slack virtual controls $\nu \in \mathbb{R}^p$ and nonnegative inequality slacks $\xi \in \mathbb{R}_{\ge 0}^r$ with exact $\ell_1$ penalty weight $\mu > 0$ (or augmented-Lagrangian multiplier updates), defining the penalized merit function

$$
J_\mu(z) = J_0(z) + \mu\bigl(\|h(z)\|_1 + \|\max(0, s(z))\|_1\bigr).
$$

At iteration $k$ around reference $z^{(k)}$ with trust-region radius $\Delta_k > 0$, each convex subproblem minimizes

$$
\hat J_\mu(z, \nu, \xi; z^{(k)}) = J_0(z) + \mu\bigl(\|\nu\|_1 + \mathbf{1}^\top \xi\bigr)
$$

over $z \in \mathcal{C}$, $\|z - z^{(k)}\| \le \Delta_k$, $\xi \ge 0$, subject to linearized dynamics $h(z^{(k)}) + Dh(z^{(k)})(z - z^{(k)}) = \nu$ and linearized nonconvex inequalities $s(z^{(k)}) + Ds(z^{(k)})(z - z^{(k)}) \le \xi$ (where concave keep-out zones retain inner-approximation safety whenever $\xi = 0$).

**Theorem (Penalized SCP convergence with nonconvex inequality constraints).** Suppose $J_0$, $h$, and $s$ are $C^1$ with locally Lipschitz gradients on compact convex $\mathcal{C}$, and steps are accepted under the trust-region ratio rule $\rho_k \ge \rho_{\min} > 0$ with adaptive $\Delta_k$ (or augmented-Lagrangian outer updates as in SCvx*). Then:
1. **Unconditional subproblem feasibility.** Every linearized convex subproblem is feasible (the iterate $z^{(k)}$ with $\nu = h(z^{(k)})$ and $\xi = \max(0, s(z^{(k)}))$ is always feasible), eliminating artificial infeasibility caused by linearized keep-out constraints.
2. **Global subsequential stationarity.** Every accumulation point $z^\star$ of accepted iterates is a Clarke stationary point of the exact penalized objective $J_\mu$ on $\mathcal{C}$.
3. **KKT recovery.** If $z^\star$ is feasible ($h(z^\star) = 0$, $s(z^\star) \le 0$) and satisfies the Mangasarian–Fromovitz constraint qualification (MFCQ) (in particular, LICQ), then $z^\star$ is a KKT stationary point of the original nonconvex proximity-operations guidance problem.

## Expansion

Breaking this frontier result into modular ready pages requires:

1. **Exactness of the $\ell_1$ mixed equality–inequality penalty under MFCQ.** Prove that for $\mu$ exceeding the dual multiplier norm bound at a feasible KKT point satisfying MFCQ, any feasible Clarke stationary point of $J_\mu$ satisfies the mixed-constraint KKT conditions of the original nonlinear program (extending the dynamics-only SCP penalty lemma to nonconvex inequalities $s(z) \le 0$).
2. **Quadratic linearization error and sufficient Cauchy decrease.** Bound $|J_\mu(z) - \hat J_\mu(z; z^{(k)})| = O(\|z - z^{(k)}\|^2)$ uniformly on compact $\mathcal{C}$ for both $h$ and $\max(0, s)$ to prove finite termination of inner trust-region shrinkage at every non-stationary iterate.
3. **Subsequential convergence and augmented-Lagrangian (SCvx*) feasibility guarantee.** Prove that telescoping merit decrease yields Clarke stationarity of accumulation points, and analyze outer penalty/multiplier updates (Oguri 2023) that force virtual-control and inequality-slack residuals $(\nu, \xi) \to 0$ when a regular feasible trajectory exists.

## Depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)
- [Sequential convex programming for nonconvex trajectory optimization](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/direct-collocation-and-convex-trajectory-optimization/sequential-convex-programming-for-nonconvex-trajectory-optimization.md)
- [Second-order cone program transcription of convexified spacecraft guidance](socp-transcription-of-convexified-spacecraft-guidance.md)
- [Conservative separating-hyperplane inner approximation of keep-out zones](convex-inner-approximation-and-separating-hyperplane-linearization.md)
- [Homogeneous quaternion quadratic form for attitude keep-out cones](quaternion-quadratic-form-for-attitude-keep-out-cones.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)
- [Sequential convex programming for nonconvex trajectory optimization](../../../../ComputerScience/heuristic-search-and-planning/robot-motion-planning/direct-collocation-and-convex-trajectory-optimization/sequential-convex-programming-for-nonconvex-trajectory-optimization.md)

## Sources

- K. Oguri, *Successive convexification with feasibility guarantee via augmented Lagrangian for non-convex optimal control problems*, Proceedings of the 62nd IEEE Conference on Decision and Control (CDC), 2023, 3296–3302, [doi:10.1109/CDC49753.2023.10383462](https://doi.org/10.1109/CDC49753.2023.10383462), Section III, Theorems 1–2.
- Y. Mao, M. Szmuk, and B. Açıkmeşe, *Successive convexification of non-convex optimal control problems and its convergence properties*, Proceedings of the 55th IEEE Conference on Decision and Control (CDC), 2016, 3636–3641, [doi:10.1109/CDC.2016.7798816](https://doi.org/10.1109/CDC.2016.7798816), Section III.
- R. Bonalli, A. Cauligi, A. Bylard, and M. Pavone, *GuSTO: Guaranteed sequential trajectory optimization via sequential convex programming*, Proceedings of the 2019 IEEE International Conference on Robotics and Automation (ICRA), 6741–6747, [doi:10.1109/ICRA.2019.8794205](https://doi.org/10.1109/ICRA.2019.8794205), Section III (SCP with nonconvex state constraints).
- D. Morgan, S.-J. Chung, and F. Y. Hadaegh, *Model predictive control of swarms of spacecraft using sequential convex programming*, Journal of Guidance, Control, and Dynamics 37(6) (2014), 1725–1740, [doi:10.2514/1.G000218](https://doi.org/10.2514/1.G000218), Section III (Spacecraft proximity SCP).
