# Free-floating space manipulator kinematics and base–manipulator Jacobians

A free-floating space manipulator consists of an unactuated 6-DOF spacecraft base carrying an $n$-joint open-chain arm in microgravity, whose inertial end-effector twist decomposes linearly as $v_e = J_b(x_b, \theta)\,\dot x_b + J_m(x_b, \theta)\,\dot\theta$.

Consider a rigid spacecraft base (body $0$) of mass $m_0 > 0$ and inertia tensor $I_0 \succ 0$ carrying an $n$-link rigid open-chain manipulator ($n \ge 1$) with single-DOF revolute or prismatic joints in a microgravity environment (zero external gravity gradient across the vehicle). Let $r_0 \in \mathbb{R}^3$ and $R_0 \in \mathrm{SO}(3)$ denote the inertial position and orientation of the base center of mass (assembled as pose $x_b = (r_0, R_0) \in \mathrm{SE}(3)$), and let $\theta = (\theta_1, \dots, \theta_n)^\top \in \mathcal{Q}_m$ denote the manipulator joint angles.

Define the **generalized base velocity** $\dot x_b = (v_0^\top, \omega_0^\top)^\top \in \mathbb{R}^6$ (where $v_0 = \dot r_0$ and $\omega_0$ are the inertial linear and angular velocities of the base) and the **joint velocity vector** $\dot\theta \in \mathbb{R}^n$. For each link $i \in \{1, \dots, n\}$ and for the end-effector ($e$), forward kinematics expresses the inertial center-of-mass position $r_i(x_b, \theta)$ and orientation $R_i(x_b, \theta)$ smoothly in $(x_b, \theta)$. Differentiating with respect to time yields the **end-effector spatial twist decomposition**

$$
v_e = \begin{pmatrix} \dot r_e \\ \omega_e \end{pmatrix} = J_b(x_b, \theta)\,\dot x_b + J_m(x_b, \theta)\,\dot\theta,
$$

where $J_b \in \mathbb{R}^{6 \times 6}$ is the **base Jacobian** (strictly invertible for every configuration, given by $J_b = \begin{pmatrix} I_3 & -[r_e - r_0]_\times \\ 0 & I_3 \end{pmatrix}$ in inertial coordinates) and $J_m \in \mathbb{R}^{6 \times n}$ is the **fixed-base manipulator Jacobian** resolved in the inertial frame. Unlike a terrestrial robot anchored to the ground ($\dot x_b \equiv 0$), the base velocity $\dot x_b$ of a free-floating space manipulator is dynamically coupled to $\dot\theta$ by momentum conservation.

## Depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Sources

- Y. Umetani and K. Yoshida, *Resolved motion rate control of space manipulators with generalized Jacobian matrix*, IEEE Transactions on Robotics and Automation 5(3) (1989), 303–314, [doi:10.1109/70.34766](https://doi.org/10.1109/70.34766), Section II (Space manipulator kinematics).
- M. Wilde, S. Kwok Choon, A. Grompone, and M. Romano, *Equations of motion of free-floating spacecraft-manipulator systems: an engineer's tutorial*, Frontiers in Robotics and AI 5 (2018), Article 41, [doi:10.3389/frobt.2018.00041](https://doi.org/10.3389/frobt.2018.00041), Section 2.
