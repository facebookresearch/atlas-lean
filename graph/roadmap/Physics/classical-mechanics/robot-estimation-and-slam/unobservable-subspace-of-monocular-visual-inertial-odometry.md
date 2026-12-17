# Four-DOF unobservable subspace of monocular visual-inertial odometry

For a rigid body carrying a six-axis IMU and a monocular bearing camera observing static 3D landmarks under a known constant gravity vector $g \in \mathbb{R}^3$, global 3D translation and yaw rotation about gravity leave all IMU inputs and camera bearings identically invariant, yielding an unobservable subspace of dimension at least four.

Consider a 3D visual-inertial odometry (VIO) / SLAM state $x = (R, p, v, b_g, b_a, p_{L_1}, \dots, p_{L_m})$ comprising body attitude $R \in \mathrm{SO}(3)$, global position $p \in \mathbb{R}^3$, global velocity $v \in \mathbb{R}^3$, constant gyroscope and accelerometer biases $b_g, b_a \in \mathbb{R}^3$, and $m \ge 1$ static 3D landmark positions $p_{L_j} \in \mathbb{R}^3$. The IMU measures body angular rate $\omega_m = \omega + b_g$ and specific force $a_m = R^\top(\dot v - g) + b_a$ (with known constant gravity $g \in \mathbb{R}^3 \setminus \{0\}$), giving kinematics $\dot R = R[\omega_m - b_g]$, $\dot p = v$, $\dot v = g + R(a_m - b_a)$, $\dot b_g = 0$, $\dot b_a = 0$, $\dot p_{L_j} = 0$. The monocular camera observes normalized bearing rays $y_j = \pi(R^\top(p_{L_j} - p))$ (where $\pi(u) = (u_1/u_3, u_2/u_3)$ for $u_3 > 0$).

**Theorem (Four-DOF VIO unobservable symmetry).** Every rigid motion $(R_\psi, \Delta p)$ in the four-dimensional subgroup $G_{\mathrm{VIO}} \subset \mathrm{SE}(3)$ of rotations $R_\psi = \exp([g/\|g\|_2]\psi)$ about $g$ and translations $\Delta p \in \mathbb{R}^3$ acts freely on the state by

$$
(R, p, v, b_g, b_a, p_{L_j}) \longmapsto (R_\psi R,\; R_\psi p + \Delta p,\; R_\psi v,\; b_g,\; b_a,\; R_\psi p_{L_j} + \Delta p)
$$

while leaving both the IMU kinematics (since $R_\psi g = g$) and every camera bearing measurement $y_j$ identically invariant. Consequently, states in the same $G_{\mathrm{VIO}}$-orbit are indistinguishable under all admissible IMU inputs, and the observability codistribution $d\mathcal{O}(x)$ has codimension at least $4$, with a four-dimensional unobservable subspace spanned by global 3D translation and global yaw rotation about $g$.

**Proof.** For any $R_\psi \in \mathrm{SO}(3)$ fixing $g$ ($R_\psi g = g$) and any $\Delta p \in \mathbb{R}^3$, the transformed trajectory satisfies $\frac{d}{dt}(R_\psi R) = (R_\psi R)[\omega_m - b_g]$, $\frac{d}{dt}(R_\psi p + \Delta p) = R_\psi v$, and

$$
\frac{d}{dt}(R_\psi v) = R_\psi g + (R_\psi R)(a_m - b_a) = g + (R_\psi R)(a_m - b_a)
$$

for the same IMU inputs $(\omega_m, a_m)$, while

$$
(R_\psi R)^\top\big((R_\psi p_{L_j} + \Delta p) - (R_\psi p + \Delta p)\big) = R^\top(p_{L_j} - p)
$$

preserves every camera bearing measurement identically. Differentiating the free $4$-parameter group action at the identity exhibits four linearly independent vector fields annihilating $d\mathcal{O}(x)$, proving $\operatorname{codim} d\mathcal{O}(x) \ge 4$.

## Depends on

- [Hermann–Krener nonlinear observability rank condition](hermann-krener-nonlinear-observability-rank-condition.md)
- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Proof depends on

- [Hermann–Krener nonlinear observability rank condition](hermann-krener-nonlinear-observability-rank-condition.md)
- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Background

- [Characterization of essential matrices by their singular values](../../../Geometry/affine-and-projective-geometry/multiple-view-geometry/essential-matrix-singular-value-characterization.md) and [An essential matrix determines four relative poses](../../../Geometry/affine-and-projective-geometry/multiple-view-geometry/four-relative-poses-from-an-essential-matrix.md): pure visual relative pose up to scale.

## Sources

- J. A. Hesch, D. G. Kottas, S. L. Bowman, and S. I. Roumeliotis, *Consistency Analysis and Improvement of Vision-Aided Inertial Navigation*, IEEE Transactions on Robotics 30(1) (2014), 158–176, [doi:10.1109/tro.2013.2277549](https://doi.org/10.1109/tro.2013.2277549), four-DOF unobservable subspace of monocular visual-inertial odometry.
