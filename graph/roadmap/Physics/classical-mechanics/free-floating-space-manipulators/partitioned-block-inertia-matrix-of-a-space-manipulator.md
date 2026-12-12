# Partitioned block inertia matrix and microgravity Lagrangian of a space manipulator

In microgravity ($V \equiv 0$), the kinetic energy of a free-floating space manipulator is $T = \frac{1}{2}(\dot x_b^\top, \dot\theta^\top) H(x_b, \theta) (\dot x_b; \dot\theta)$, where the symmetric positive-definite system inertia matrix partitions into base ($H_b$), coupling ($H_{bm}$), and manipulator ($H_m$) blocks.

For a free-floating spacecraft base (body $0$, mass $m_0 > 0$, inertial inertia tensor $I_0 \succ 0$) with an $n$-link open-chain manipulator (masses $m_i > 0$, inertial inertia tensors $I_i \succ 0$, link linear/angular Jacobians $J_{v,i}, J_{\omega,i} \in \mathbb{R}^{3 \times n}$ relative to the base), let $M_{\mathrm{tot}} = m_0 + \sum_{i=1}^n m_i > 0$ be the total system mass and $r_g = M_{\mathrm{tot}}^{-1}(m_0 r_0 + \sum_{i=1}^n m_i r_i)$ be the composite system center of mass.

In microgravity (zero gravitational potential, $V \equiv 0$), the system Lagrangian equals the total kinetic energy $L = T = \frac{1}{2}\sum_{i=0}^n (m_i \|v_i\|^2 + \omega_i^\top I_i \omega_i)$ and takes the block-quadratic form

$$
T(x_b, \theta, \dot x_b, \dot\theta) = \frac{1}{2} \begin{pmatrix} \dot x_b \\ \dot\theta \end{pmatrix}^\top \begin{pmatrix} H_b & H_{bm} \\ H_{bm}^\top & H_m \end{pmatrix} \begin{pmatrix} \dot x_b \\ \dot\theta \end{pmatrix},
$$

defining the **partitioned system inertia matrix** $H \in \mathbb{R}^{(6+n)\times(6+n)}$ with blocks:
- **Base inertia block** $H_b \in \mathbb{R}^{6 \times 6}$:

$$
H_b = \begin{pmatrix} M_{\mathrm{tot}} I_3 & -M_{\mathrm{tot}}[r_g - r_0]_\times \\ M_{\mathrm{tot}}[r_g - r_0]_\times & H_\omega \end{pmatrix}, \qquad H_\omega = I_0 + \sum_{i=1}^n \bigl(I_i - m_i [r_i - r_0]_\times^2\bigr).
$$

- **Base–manipulator dynamic coupling block** $H_{bm} = \begin{pmatrix} J_{Tw} \\ H_{\omega m} \end{pmatrix} \in \mathbb{R}^{6 \times n}$, where $J_{Tw} = \sum_{i=1}^n m_i J_{v,i}$ and $H_{\omega m} = \sum_{i=1}^n \bigl(I_i J_{\omega,i} + m_i [r_i - r_0]_\times J_{v,i}\bigr)$.
- **Manipulator joint-space inertia block** $H_m = \sum_{i=1}^n \bigl(J_{v,i}^\top m_i J_{v,i} + J_{\omega,i}^\top I_i J_{\omega,i}\bigr) \in \mathbb{R}^{n \times n}$.

Because $H \succ 0$ is symmetric positive definite (assuming every joint moves at least one positive-mass/inertia body), its leading principal block $H_b \succ 0$ and trailing block $H_m \succ 0$ are both symmetric positive definite and everywhere invertible.

## Depends on

- [Spatial inertia matrix and rigid-body kinetic energy](../robot-dynamics-and-control/spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Euler–Lagrange manipulator equation of an open chain](../robot-dynamics-and-control/euler-lagrange-manipulator-equation-of-an-open-chain.md)
- [Positive definiteness of the manipulator mass matrix](../robot-dynamics-and-control/positive-definiteness-of-the-manipulator-mass-matrix.md)
- [Free-floating space manipulator kinematics and base–manipulator Jacobians](free-floating-space-manipulator-kinematics-and-jacobians.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](../robot-dynamics-and-control/spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [Positive definiteness of the manipulator mass matrix](../robot-dynamics-and-control/positive-definiteness-of-the-manipulator-mass-matrix.md)

## Sources

- Y. Umetani and K. Yoshida, *Resolved motion rate control of space manipulators with generalized Jacobian matrix*, IEEE Transactions on Robotics and Automation 5(3) (1989), 303–314, [doi:10.1109/70.34766](https://doi.org/10.1109/70.34766), Section II, Eqs. (1)–(5).
- K. Yoshida and Y. Umetani, *Control of space manipulators with generalized Jacobian matrix*, in *Space Robotics: Dynamics and Control* (Y. Xu and T. Kanade, eds.), Springer, 1993, [doi:10.1007/978-1-4615-3588-1_6](https://doi.org/10.1007/978-1-4615-3588-1_6), Chapter 6, Section 6.2.
- B. Siciliano and O. Khatib (eds.), *Springer Handbook of Robotics*, 2nd edition, Springer, 2016, [doi:10.1007/978-3-319-32552-1](https://doi.org/10.1007/978-3-319-32552-1), Chapter 55 (Space Robotics, Section 55.2).
