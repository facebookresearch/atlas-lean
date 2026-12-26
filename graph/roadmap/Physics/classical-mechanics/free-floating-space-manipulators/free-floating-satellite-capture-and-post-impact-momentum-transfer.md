# Free-floating robotic satellite capture and post-impact momentum transfer

During rigid robotic capture of a tumbling target satellite in microgravity, total composite linear and angular momentum is conserved instantaneously across the impact, determining the post-capture base and joint velocities and the composite momentum that must be absorbed without exceeding actuator limits.

Consider a free-floating chaser space manipulator (inertia matrix $H(x_b, \theta) \succ 0$, pre-impact velocities $\dot x_b^-, \dot\theta^-$, end-effector Jacobian $J = [J_b,\, J_m] \in \mathbb{R}^{6 \times (6+n)}$) capturing a free-floating rigid target satellite (mass $m_t > 0$, inertia tensor $I_t \succ 0$ about its center of mass $r_t$) via an instantaneous rigid grasp at the end-effector contact point $r_e$ (no external forces or torques during impact). Let $v_{t,e}^- = (\dot r_t^- + \omega_t^- \times (r_e - r_t),\; \omega_t^-)^\top \in \mathbb{R}^6$ denote the pre-impact rigid-body twist of the target's grasp point (obtained from the center-of-mass twist by spatial-velocity transport), and let $M_t \in \mathbb{R}^{6 \times 6}$ denote the target's symmetric positive-definite spatial inertia matrix transported to the same end-effector grasp point.

Across the rigid impact, the configuration $(x_b, \theta)$ remains fixed while the generalized velocity jumps from $\dot q^- = (\dot x_b^-, \dot\theta^-)^\top$ to $\dot q^+ = (\dot x_b^+, \dot\theta^+)^\top$ and the target grasp-point twist jumps from $v_{t,e}^-$ to $v_{t,e}^+$ subject to the rigid-grasp kinematic constraint $v_{t,e}^+ = J \dot q^+$.

**Theorem (Composite momentum transfer and post-capture velocity).**
1. **Impulse–momentum balance and unique post-capture state.** Across the rigid capture impact with unknown contact impulse wrench $\Lambda \in \mathbb{R}^6$ (resolved at the grasp point), the chaser and target obey $H(\dot q^+ - \dot q^-) = -J^\top \Lambda$ and $M_t (v_{t,e}^+ - v_{t,e}^-) = \Lambda$. Eliminating $\Lambda$ via $v_{t,e}^+ = J\dot q^+$ yields the composite post-capture inertia matrix $H_{\mathrm{comp}} = H + J^\top M_t J \succ 0$ and the unique post-capture generalized velocity

$$
\dot q^+ = \bigl(H + J^\top M_t J\bigr)^{-1}\bigl(H \dot q^- + J^\top M_t v_{t,e}^-\bigr), \qquad \Lambda = \bigl(M_t^{-1} + J H^{-1} J^\top\bigr)^{-1}\bigl(J\dot q^- - v_{t,e}^-\bigr).
$$

2. **Total momentum conservation and kinetic-energy dissipation.** The total inertial linear and angular momentum of the chaser–target composite is strictly conserved across the capture ($\mathcal{P}_{\mathrm{comp}}^+ = \mathcal{P}_{\mathrm{chaser}}^- + \mathcal{P}_{\mathrm{target}}^-$), while the post-capture kinetic energy strictly decreases whenever the pre-impact relative grasp-point velocity is nonzero ($J\dot q^- \neq v_{t,e}^-$):

$$
\Delta T = T^+ - T^- = -\frac{1}{2}\bigl(J\dot q^- - v_{t,e}^-\bigr)^\top \bigl(M_t^{-1} + J H^{-1} J^\top\bigr)^{-1}\bigl(J\dot q^- - v_{t,e}^-\bigr) \le 0.
$$

3. **Zero-impact impedance matching and post-capture detumbling.** The impact wrench vanishes ($\Lambda = 0$) if and only if the chaser matches the target grasp-point twist ($J\dot q^- = v_{t,e}^-$). After capture, because internal joint torques and internal reaction wheels both conserve total composite angular momentum, removing nonzero total composite momentum $\mathcal{P}_{\mathrm{comp}}^+ \neq 0$ from the system strictly requires external torque/force (e.g., attitude thrusters); internal reaction wheels can absorb angular momentum into rotor spin only up to wheel momentum saturation, while manipulator reaction-null-space damping reduces base-attitude excitation during detumbling.

## Expansion

- Prove that for matrices $A, C, U, V$ over a commutative ring such that $A$, $C$, and $C^{-1} + V A^{-1} U$ are invertible, $(A + U C V)^{-1} = A^{-1} - A^{-1} U (C^{-1} + V A^{-1} U)^{-1} V A^{-1}$ (The mathlib Community, 2026, `Matrix.add_mul_mul_inv_eq_sub`).

Decomposing this frontier capture result into modular ready concept pages requires:

1. **Composite spatial-inertia transport and positive definiteness.** Transport the target spatial inertia $M_t \succ 0$ to the end-effector grasp point via the adjoint map and prove $H_{\mathrm{comp}} = H + J^\top M_t J \succ 0$ and $M_t^{-1} + J H^{-1} J^\top \succ 0$.
2. **Exact impulse-wrench inversion via Woodbury identity.** Prove $\dot q^+ = \dot q^- - H^{-1} J^\top (M_t^{-1} + J H^{-1} J^\top)^{-1}(J\dot q^- - v_t^-)$ and verify $\Delta T = -\frac{1}{2}(J\dot q^- - v_t^-)^\top (M_t^{-1} + J H^{-1} J^\top)^{-1}(J\dot q^- - v_t^-) \le 0$ (inelastic plastic-impact energy loss).
3. **Post-capture momentum distribution between base and manipulator.** Formulate the reactionless post-capture momentum-absorption problem allocating target angular momentum into manipulator joints vs. base reaction wheels (Yoshida & Nakanishi 2003; Dimitrov & Yoshida 2004).

## Depends on

- [Spatial inertia matrix and rigid-body kinetic energy](../robot-dynamics-and-control/spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)
- [Umetani–Yoshida Generalized Jacobian Matrix (GJM)](umetani-yoshida-generalized-jacobian-matrix.md)
- [Reactionless manipulation theorem: zero base-attitude disturbance via the reaction null-space](reactionless-manipulation-zero-base-attitude-disturbance.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](../robot-dynamics-and-control/spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Conservation of total linear and angular momentum for a free-floating space manipulator](conservation-of-linear-and-angular-momentum-in-microgravity.md)

## Sources

- K. Yoshida, D. Dimitrov, and H. Nakanishi, *On the capture of tumbling satellite by a space robot*, Proceedings of the 2006 IEEE/RSJ International Conference on Intelligent Robots and Systems (IROS), 4127–4132, [doi:10.1109/IROS.2006.281880](https://doi.org/10.1109/IROS.2006.281880), Sections II–III (Impulse–momentum impact model and post-capture momentum distribution).
- A. Flores-Abad, O. Ma, K. Pham, and S. Ulrich, *A review of space robotics technologies for on-orbit servicing*, Progress in Aerospace Sciences 68 (2014), 1–26, [doi:10.1016/j.paerosci.2014.03.002](https://doi.org/10.1016/j.paerosci.2014.03.002), Section 4 (Capture dynamics and post-capture detumbling).
- The mathlib Community (2026), [`Matrix.add_mul_mul_inv_eq_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.lean#L616 "Matrix.add_mul_mul_inv_eq_sub").
