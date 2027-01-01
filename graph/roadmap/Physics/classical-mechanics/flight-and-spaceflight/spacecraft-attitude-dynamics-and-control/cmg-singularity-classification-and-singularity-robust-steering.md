# CMG singularity classification and singularity-robust steering

An SGCMG configuration $\delta$ is singular if and only if all torque axes $\hat t_i(\delta_i)$ are orthogonal to a unit singular vector $u \in S^2$. At rank two, a nondegenerate projected Hessian distinguishes elliptic from hyperbolic singularities.

Let $C(\delta) = h_0[\hat t_1(\delta_1) \;\cdots\; \hat t_m(\delta_m)] \in \mathbb{R}^{3 \times m}$ ($m \ge 4$) be the torque Jacobian of an SGCMG cluster with total momentum $h_{\mathrm{cmg}}(\delta) = h_0 \sum_{i=1}^m \hat h_i(\delta_i)$. A gimbal state $\delta \in \mathbb{T}^m$ is a **singular state** if $\operatorname{rank} C(\delta) < 3$, equivalently if $\det(C(\delta) C(\delta)^\top) = 0$.

**Theorem (Bedrossian–Paradiso–Bergmann–Rowell singularity characterization and classification).**
1. **Geometric singular-direction condition.** A state $\delta$ is singular if and only if there exists a unit **singular vector** $u \in S^2$ such that $u^\top \hat t_i(\delta_i) = 0$ for every $i = 1, \dots, m$. Equivalently, every rotor momentum vector attains an extremal projection along $u$:

$$
u^\top \hat h_i(\delta_i) = \varepsilon_i \sqrt{1 - (u^\top \hat g_i)^2}, \qquad \varepsilon_i \in \{-1, +1\},
$$

with $2^m$ sign choices, which need not give distinct surfaces in momentum space. Taking all signs positive maximizes the projection along $u$ and gives points on the **external saturation envelope**. Mixed signs need not give interior points.
2. **Elliptic vs. hyperbolic null-motion escapability.** Suppose $\operatorname{rank} C(\delta) = 2$ with unique (up to sign) singular vector $u \in S^2$, and let $N \in \mathbb{R}^{m \times (m - 2)}$ be a basis for $\ker C(\delta)$. The second-order change of momentum along $u$ under a zero-torque null motion $\dot\delta = N \alpha$ is governed by the symmetric $(m-2)\times(m-2)$ projected Hessian

$$
Q(\delta, u) = N^\top P(\delta, u) N, \qquad P(\delta, u) = \operatorname{diag}\!\bigl(-h_0 (u^\top \hat h_1(\delta_1)),\, \dots,\, -h_0 (u^\top \hat h_m(\delta_m))\bigr).
$$

If $Q(\delta, u)$ is **strictly definite** (all eigenvalues of the same strict sign), the singularity is **elliptic** and cannot be escaped by smooth null motion alone; if $Q(\delta, u)$ is **strictly indefinite** (both strictly positive and strictly negative eigenvalues, nondegenerate hyperbolic), the singularity is **hyperbolic** and admits zero-torque null directions increasing and decreasing momentum along $u$ (when $Q(\delta, u)$ is merely semidefinite or degenerate, higher-order terms govern escapability, and degenerate hyperbolic singularities can still block null-motion escape; Kurokawa 2007).
3. **Singularity-robust (SR) steering.** Near singularities where the Moore–Penrose law $\dot\delta = C^\top(C C^\top)^{-1}\tau_{\mathrm{cmd}}$ blows up, the damped singularity-robust inverse

$$
\dot\delta = C(\delta)^\top \bigl(C(\delta) C(\delta)^\top + \lambda(\delta) I_3\bigr)^{-1} \tau_{\mathrm{cmd}}, \qquad \lambda(\delta) > 0,
$$

is well-defined at every configuration, trading bounded directional torque error along $u$ for the pointwise rate bound $\|\dot\delta\|_2 \le \|\tau_{\mathrm{cmd}}\|_2/(2\sqrt{\lambda(\delta)})$.

## Depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Extremal spin projections of a single-gimbal rotor](../control-moment-gyroscopes/extremal-spin-projections.md)
- [Zero projection deficit and singular directions of a CMG cluster](../control-moment-gyroscopes/zero-deficit-and-singular-directions.md)
- [Projected momentum Hessian and second variation along initially null curves](../control-moment-gyroscopes/projected-momentum-increments.md)
- [Implicit function theorem for real maps](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Morse normal form at a nondegenerate critical point](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/morse-theory/morse-lemma.md)
- [Simultaneous rate and residual damping limits](../control-moment-gyroscopes/simultaneous-rate-and-residual-damping-limits.md), for the bounds at a fixed configuration under positive scalar damping.

## Expansion

Breaking this umbrella frontier result into ready concept pages requires:

1. The external envelope and internal singular sheets for the different signs of the rotor projections, including coincidences at axial directions.
2. Local trapping and escape along constant-momentum curves at rank two, including the distinction between degenerate and nondegenerate singularities.
3. Uniform rate bounds for configuration-dependent damping and off-diagonal generalized SR steering (Wie 2005) to avoid pure-elliptic deadlock.

## Sources

- N. S. Bedrossian, J. Paradiso, E. V. Bergmann, and D. Rowell, *Steering law design for redundant single-gimbal control moment gyroscopes*, Journal of Guidance, Control, and Dynamics 13(6) (1990), 1083–1089, [doi:10.2514/3.20582](https://doi.org/10.2514/3.20582), Sections II–IV (Singularity classification via projected Hessian Q).
- B. Wie, *Singularity escape/avoidance steering logic for control moment gyro systems*, Journal of Guidance, Control, and Dynamics 28(5) (2005), 948–956, [doi:10.2514/1.10136](https://doi.org/10.2514/1.10136), Sections II–III (Singularity-robust inverse steering).
- H. Kurokawa, *Survey of theory and steering laws of single-gimbal control moment gyros*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1331–1340, [doi:10.2514/1.27316](https://doi.org/10.2514/1.27316), Sections III–IV (Elliptic/hyperbolic singularities and steering).
