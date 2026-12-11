# Dynamic singularities versus kinematic singularities of free-floating space manipulators

A free-floating space manipulator encounters a dynamic singularity whenever $\operatorname{rank} J^*(x_b, \theta) < \min(6, n)$; unlike fixed-base kinematic singularities, dynamic singularities depend on link inertia parameters, their Cartesian workspace locations depend on base attitude $R_0$, and neither singularity set contains the other in general.

Let a free-floating space manipulator have $n$ joints, fixed-base Jacobian $J_m(x_b, \theta) \in \mathbb{R}^{6 \times n}$, base Jacobian $J_b(x_b, \theta) \in \mathbb{R}^{6 \times 6}$ (invertible), inertia blocks $H_b \succ 0$ and $H_{bm}$, and Generalized Jacobian Matrix $J^*(x_b, \theta) = J_m - J_b H_b^{-1} H_{bm}$. A configuration $(x_b, \theta)$ is a **kinematic singularity** if $\operatorname{rank} J_m(x_b, \theta) < \min(6, n)$ and a **dynamic singularity** if $\operatorname{rank} J^*(x_b, \theta) < \min(6, n)$.

**Theorem (Papadopoulos–Dubowsky characterization of dynamic vs. kinematic singularities).**
1. **Block-matrix rank equivalence.** Consider the $(6 + 6) \times (6 + n)$ augmented matrix $M_{\mathrm{aug}} = \begin{pmatrix} H_b & H_{bm} \\ J_b & J_m \end{pmatrix}$. Because $H_b$ is invertible, the Schur complement of $H_b$ in $M_{\mathrm{aug}}$ is precisely $J^* = J_m - J_b H_b^{-1} H_{bm}$, so

$$
\operatorname{rank} J^*(x_b, \theta) = \operatorname{rank} \begin{pmatrix} H_b & H_{bm} \\ J_b & J_m \end{pmatrix} - 6.
$$

In particular, for a non-redundant arm ($n = 6$), $(x_b, \theta)$ is dynamically singular if and only if $\det M_{\mathrm{aug}} = (\det H_b)(\det J^*) = 0$.
2. **Non-coincidence of dynamic and kinematic singularities.** For finite base mass and inertia ($H_{bm} \neq 0$), a configuration can be dynamically singular ($\operatorname{rank} J^* < \min(6, n)$) while strictly nonsingular kinematically ($\operatorname{rank} J_m = \min(6, n)$), and conversely a kinematically singular configuration ($\operatorname{rank} J_m < \min(6, n)$) can be dynamically nonsingular ($\operatorname{rank} J^* = \min(6, n)$) (demonstrated explicitly for planar 2-link and spatial 6-DOF free-floating arms in Papadopoulos & Dubowsky 1993).
3. **Dependence on mass distribution and path history.** While $\operatorname{rank} J^*(x_b, \theta)$ is invariant under rigid rotation $R_0$ of the whole spacecraft–arm system (so dynamic singularity sets in joint space depend on $\theta$ and the link mass/inertia ratios via $H_b^{-1} H_{bm}$), the **inertial Cartesian locations** $r_e(R_0, \theta)$ at which dynamic singularities occur depend on the base attitude $R_0$, which itself depends on the prior joint-space path history because angular-momentum conservation is nonholonomic.

## Depends on

- [Umetani–Yoshida Generalized Jacobian Matrix (GJM)](umetani-yoshida-generalized-jacobian-matrix.md)
- [Nonholonomic base-attitude drift (geometric phase) from cyclic joint motion](nonholonomic-base-attitude-drift-from-cyclic-joint-motion.md)

## Proof depends on

- [Umetani–Yoshida Generalized Jacobian Matrix (GJM)](umetani-yoshida-generalized-jacobian-matrix.md)

## Sources

- E. Papadopoulos and S. Dubowsky, *Dynamic singularities in free-floating space manipulators*, ASME Journal of Dynamic Systems, Measurement, and Control 115(1) (1993), 44–52, [doi:10.1115/1.2897406](https://doi.org/10.1115/1.2897406), Section 3 (Characterization of dynamic singularities).
- Y. Umetani and K. Yoshida, *Resolved motion rate control of space manipulators with generalized Jacobian matrix*, IEEE Transactions on Robotics and Automation 5(3) (1989), 303–314, [doi:10.1109/70.34766](https://doi.org/10.1109/70.34766), Section III.
