# Observability inconsistency of standard EKF visual-inertial odometry

Linearizing monocular VIO in a standard EKF about shifting state estimates $(\hat x_{k|k}, \hat x_{k|k-1})$ breaks the algebraic nullspace relation between consecutive state-transition and measurement Jacobians, spuriously reducing the linearized unobservable subspace dimension from $4$ to $3$ (making yaw appear observable) and causing filter inconsistency.

Consider the linearized discrete-time error propagation and measurement update of a monocular VIO Extended Kalman Filter with state-transition Jacobians $\Phi(k, 0) = \Phi_{k-1} \cdots \Phi_0$ and measurement Jacobians $H_k$ evaluated along the estimated trajectory, forming the stacked linearized observability matrix

$$
\mathcal{M} = \begin{bmatrix} H_0^\top & (H_1 \Phi(1, 0))^\top & \cdots & (H_k \Phi(k, 0))^\top \end{bmatrix}^\top.
$$

Let $N_0 \in \mathbb{R}^{n \times 4}$ span the exact 4-DOF unobservable subspace (3D global translation and global yaw rotation about gravity) at time $0$.

**Theorem (Hesch–Kottas–Bowman–Roumeliotis, 2014).**

1. **Spurious yaw observability in standard EKF-VIO.** When $\Phi_k$ and $H_k$ are evaluated at different pre-update and post-update estimates ($\hat x_{k|k-1} \ne \hat x_{k|k}$), the global-translation columns remain in $\ker \mathcal{M}$, but the yaw-rotation column $N_{0,\psi}$ generally fails to satisfy $H_k \Phi(k, 0) N_{0,\psi} = 0$, causing $\dim \ker \mathcal{M}$ to drop from $4$ to $3$. Consequently, the filter extracts spurious yaw information from bearing measurements and underestimates yaw error variance (filter inconsistency).

2. **Observability-constrained restoration.** Modifying the linearized transition and measurement Jacobians via the Observability-Constrained VINS (OC-VINS) projection conditions $\Phi_k N_k = N_{k+1}$ and $H_k N_k = 0$ preserves $\dim \ker \mathcal{M} = 4$ identically for all $k \ge 0$.

## Expansion

A modular breakdown into self-contained concept pages requires:

1. **Exact discrete-time transition matrix for VIO error states.** Derive the analytical block form of $\Phi(k, 0)$ for the 15-state plus landmark VIO error dynamics and compute $\Phi(k, 0) N_0$ explicitly at exact versus shifted linearization points.

2. **Rank drop proof for standard EKF-VIO.** Show explicitly that $H_k \Phi(k, 0) N_{0,\psi}$ contains a nonzero residual proportional to $(\hat p_{k|k} - \hat p_{k|k-1}) \times g$ and orientation update discrepancies, proving $\dim \ker \mathcal{M} = 3$ generically (Hesch et al. 2014).

3. **Observability-constrained VINS nullspace invariance.** Prove that solving the constrained minimization for modified Jacobians $(\Phi_k^\star, H_k^\star)$ satisfying $\Phi_k^\star N_k = N_{k+1}$ and $H_k^\star N_k = 0$ enforces $N_0 \subseteq \ker \mathcal{M}$ for all $k \ge 0$ (Hesch et al. 2014).

## Depends on

- [Four-DOF unobservable subspace of monocular visual-inertial odometry](unobservable-subspace-of-monocular-visual-inertial-odometry.md)
- [Extended Kalman filter recursion for nonlinear state-space models](extended-kalman-filter-recursion-on-nonlinear-systems.md)

## Proof depends on

- [Four-DOF unobservable subspace of monocular visual-inertial odometry](unobservable-subspace-of-monocular-visual-inertial-odometry.md)
- [Extended Kalman filter recursion for nonlinear state-space models](extended-kalman-filter-recursion-on-nonlinear-systems.md)

## Background

- [Invariant extended Kalman filter and exact log-linear error dynamics](invariant-ekf-exact-log-linear-error-dynamics.md): Lie-group alternative that preserves observability structurally without Jacobian projection.

## Sources

- J. A. Hesch, D. G. Kottas, S. L. Bowman, and S. I. Roumeliotis, *Consistency Analysis and Improvement of Vision-Aided Inertial Navigation*, IEEE Transactions on Robotics 30(1) (2014), 158–176, [doi:10.1109/tro.2013.2277549](https://doi.org/10.1109/tro.2013.2277549), standard EKF-VIO observability inconsistency and observability-constrained filtering.
- A. Barrau and S. Bonnabel, *The Invariant Extended Kalman Filter as a Stable Observer*, IEEE Transactions on Automatic Control 62(4) (2017), 1797–1812, [doi:10.1109/TAC.2016.2594085](https://doi.org/10.1109/TAC.2016.2594085), observability preservation of invariant EKF in SLAM.
