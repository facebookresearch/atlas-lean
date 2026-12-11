# Boundary and folded singularities of the planar two-link revolute arm

When the non-singularity hypothesis $\sin\theta_2 \ne 0$ fails at $\theta_2 \equiv 0$ ($\|p\|_2 = 2$) or $\theta_2 \equiv \pi$ ($\|p\|_2 = 0$), the planar 2R Jacobian drops to rank $1$, instantaneous radial velocity is unattainable, $J^{-1}$ blows up, and damped least-squares control restores bounded joint velocities.

Let $J(\theta_1, \theta_2) \in \mathbb{R}^{2 \times 2}$ be the Jacobian of the unit-link planar 2R arm ($L_1 = L_2 = 1$), and define the unit radial vector $u_{\mathrm{rad}}(\theta_1) = (\cos\theta_1, \sin\theta_1)^\top$ and tangential vector $u_{\mathrm{tan}}(\theta_1) = (-\sin\theta_1, \cos\theta_1)^\top$.

1. **Exact singularity locus.** $\det J(\theta_1, \theta_2) = 0$ if and only if $\theta_2 \equiv 0 \pmod{2\pi}$ (outer boundary $\|p\|_2 = 2$) or $\theta_2 \equiv \pi \pmod{2\pi}$ (folded origin $\|p\|_2 = 0$). At every singular configuration, $\operatorname{rank} J(\theta_1, \theta_2) = 1$.
2. **Unattainable radial velocity and null space.** At both $\theta_2 = 0$ and $\theta_2 = \pi$,

    $$
    u_{\mathrm{rad}}(\theta_1)^\top J(\theta_1, \theta_2) = (0, 0), \qquad \operatorname{range} J(\theta_1, \theta_2) = \operatorname{span}\{u_{\mathrm{tan}}(\theta_1)\},
    $$

    so no finite joint velocity $\dot\theta \in \mathbb{R}^2$ produces a nonzero radial end-effector velocity $v$ with $u_{\mathrm{rad}}(\theta_1)^\top v \ne 0$.

3. **Failure of exact inversion and damped least-squares regularization.** Whenever $\sin\theta_2 \ne 0$, $J(\theta_1, \theta_2)$ is invertible, and $\|J(\theta_1, \theta_2)^{-1}\|_2 \to \infty$ as $\sin\theta_2 \to 0$. For any damping $\lambda > 0$, the damped least-squares operator $J_\lambda^+ = J^\top (J J^\top + \lambda^2 I_2)^{-1}$ remains smooth and bounded everywhere with $\|J_\lambda^+\|_2 \le 1/(2\lambda)$.

## Depends on

- [Jacobian determinant and manipulability of the planar two-link revolute arm](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md)
- [Kinematic singularities and frame invariance of rank deficiency](kinematic-singularities-and-frame-invariance-of-rank-deficiency.md)
- [Damped least-squares inverse kinematics near singularities](damped-least-squares-inverse-kinematics-near-singularities.md)

## Proof depends on

- [Jacobian determinant and manipulability of the planar two-link revolute arm](planar-two-link-revolute-arm-jacobian-determinant-and-manipulability.md)
- [Kinematic singularities and frame invariance of rank deficiency](kinematic-singularities-and-frame-invariance-of-rank-deficiency.md)
- [Damped least-squares inverse kinematics near singularities](damped-least-squares-inverse-kinematics-near-singularities.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Chapter 5, introduction (2R example: the Jacobian is singular when $\theta_2$ is $0°$ or $180°$, whatever $\theta_1$, and the tip cannot move in certain directions), pp. 171–173; Section 5.3, Singularity Analysis (general rank-deficiency definition and its frame invariance), pp. 191–195.
- C. W. Wampler, *Manipulator Inverse Kinematic Solutions Based on Vector Formulations and Damped Least-Squares Methods*, IEEE Transactions on Systems, Man, and Cybernetics 16(1) (1986), 93–101, [doi:10.1109/TSMC.1986.289285](https://doi.org/10.1109/TSMC.1986.289285), Sections II–III, Damped least-squares inverse kinematics near singularities, pp. 94–99.
- Y. Nakamura and H. Hanafusa, *Inverse Kinematic Solutions With Singularity Robustness for Robot Manipulator Control*, Journal of Dynamic Systems, Measurement, and Control 108(3) (1986), 163–171, [doi:10.1115/1.3143764](https://doi.org/10.1115/1.3143764), Section 2, Singularity-robust inverse, pp. 164–167.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 3 (Differential Kinematics and Statics), Kinematic singularities and damped least-squares inverse.
