# CMG singularity classification and singularity-robust steering

An SGCMG configuration $\delta$ is singular if and only if all torque axes $\hat t_i(\delta_i)$ are orthogonal to a unit singular vector $u \in S^2$; the second-order projection Hessian classifies internal singularities into escapable hyperbolic and inescapable elliptic types.

Let $C(\delta) = h_0[\hat t_1(\delta_1) \;\cdots\; \hat t_m(\delta_m)] \in \mathbb{R}^{3 \times m}$ ($m \ge 4$) be the torque Jacobian of an SGCMG cluster with total momentum $h_{\mathrm{cmg}}(\delta) = h_0 \sum_{i=1}^m \hat h_i(\delta_i)$. A gimbal state $\delta \in \mathbb{T}^m$ is a **singular state** if $\operatorname{rank} C(\delta) < 3$, equivalently if $\det(C(\delta) C(\delta)^\top) = 0$.

**Theorem (Bedrossian–Paradiso–Bergmann–Rowell singularity characterization and classification).**
1. **Geometric singular-direction condition.** A state $\delta$ is singular if and only if there exists a unit **singular vector** $u \in S^2$ such that $u^\top \hat t_i(\delta_i) = 0$ for every $i = 1, \dots, m$. Equivalently, every rotor momentum vector attains an extremal projection along $u$:

$$
u^\top \hat h_i(\delta_i) = \varepsilon_i \sqrt{1 - (u^\top \hat g_i)^2}, \qquad \varepsilon_i \in \{-1, +1\},
$$

defining a $2^m$-sheeted family of singular surfaces in momentum space (with $\varepsilon_i = +1$ for all $i$ forming the **external saturation envelope**, and mixed signs yielding **internal singular surfaces**).
2. **Elliptic vs. hyperbolic null-motion escapability.** Suppose $\operatorname{rank} C(\delta) = 2$ with unique (up to sign) singular vector $u \in S^2$, and let $N \in \mathbb{R}^{m \times (m - 2)}$ be a basis for $\ker C(\delta)$. The second-order change of momentum along $u$ under a zero-torque null motion $\dot\delta = N \alpha$ is governed by the symmetric $(m-2)\times(m-2)$ projected Hessian

$$
Q(\delta, u) = N^\top P(\delta, u) N, \qquad P(\delta, u) = \operatorname{diag}\!\bigl(-h_0 (u^\top \hat h_1(\delta_1)),\, \dots,\, -h_0 (u^\top \hat h_m(\delta_m))\bigr).
$$

If $Q(\delta, u)$ is **strictly definite** (all eigenvalues of the same strict sign), the singularity is **elliptic** and cannot be escaped by smooth null motion alone; if $Q(\delta, u)$ is **strictly indefinite** (both strictly positive and strictly negative eigenvalues, nondegenerate hyperbolic), the singularity is **hyperbolic** and admits zero-torque null directions increasing and decreasing momentum along $u$ (when $Q(\delta, u)$ is merely semidefinite or degenerate, higher-order terms govern escapability, and degenerate hyperbolic singularities can still block null-motion escape; Kurokawa 2007).
3. **Singularity-robust (SR) steering.** Near singularities where the Moore–Penrose law $\dot\delta = C^\top(C C^\top)^{-1}\tau_{\mathrm{cmd}}$ blows up, the damped singularity-robust inverse

$$
\dot\delta = C(\delta)^\top \bigl(C(\delta) C(\delta)^\top + \lambda(\delta) I_3\bigr)^{-1} \tau_{\mathrm{cmd}}, \qquad \lambda(\delta) > 0,
$$

is globally well-defined and bounded on $\mathbb{T}^m$, trading bounded directional torque error along $u$ for bounded gimbal rates.

## Expansion

Breaking this umbrella frontier result into ready concept pages requires:

1. **Singular-surface geometry lemma.** Prove that $u^\top (\hat g_i \times \hat h_i) = 0$ with $\hat h_i \perp \hat g_i$ and $\|\hat h_i\| = 1$ holds if and only if $u^\top \hat h_i = \pm\sqrt{1 - (u^\top \hat g_i)^2}$ (and handle the degenerate case $u = \pm \hat g_i$, where the $i$-th CMG is orthogonal to $u$ for all $\delta_i$).
2. **Second-order null-motion Hessian expansion.** Differentiate $u^\top h_{\mathrm{cmg}}(\delta(s))$ twice along a null curve $C(\delta(0))\delta'(0) = 0$ using $\frac{d\hat t_i}{d\delta_i} = -\hat h_i$ to derive $Q(\delta, u) = N^\top P(\delta, u) N$ and prove local escapability (hyperbolic) versus local trapping (elliptic) via the Morse lemma.
3. **Singularity-robust inverse torque-error and gimbal-rate bounds.** Express the torque residual $\tau_{\mathrm{cmd}} - C\dot\delta$ and gimbal norm $\|\dot\delta\|$ in terms of the singular values $\sigma_1 \ge \sigma_2 \ge \sigma_3 \ge 0$ of $C(\delta)$ and damping $\lambda(\delta) > 0$, plus off-diagonal generalized SR steering (Wie 2005) to avoid pure-elliptic deadlock.

## Depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Proof depends on

- [Single-gimbal control moment gyroscope dynamics and torque Jacobian](single-gimbal-cmg-dynamics-and-torque-jacobian.md)

## Sources

- N. S. Bedrossian, J. Paradiso, E. V. Bergmann, and D. Rowell, *Steering law design for redundant single-gimbal control moment gyroscopes*, Journal of Guidance, Control, and Dynamics 13(6) (1990), 1083–1089, [doi:10.2514/3.20582](https://doi.org/10.2514/3.20582), Sections II–IV (Singularity classification via projected Hessian Q).
- B. Wie, *Singularity escape/avoidance steering logic for control moment gyro systems*, Journal of Guidance, Control, and Dynamics 28(5) (2005), 948–956, [doi:10.2514/1.10136](https://doi.org/10.2514/1.10136), Sections II–III (Singularity-robust inverse steering).
- H. Kurokawa, *Survey of theory and steering laws of single-gimbal control moment gyros*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1331–1340, [doi:10.2514/1.27316](https://doi.org/10.2514/1.27316), Sections III–IV (Elliptic/hyperbolic singularities and steering).
