# Damped least-squares inverse kinematics near singularities

For any Jacobian $J \in \mathbb{R}^{m \times n}$ (including rank-deficient singular matrices) and damping $\lambda > 0$, minimizing $\|J\dot\theta - v\|_2^2 + \lambda^2\|\dot\theta\|_2^2$ defines a damped operator $J_\lambda^+$ with spectral norm bounded by $1/(2\lambda)$, yielding $\|\dot\theta_\lambda\|_2 \le \|v\|_2/(2\lambda)$ and converging to $J^\dagger v$ as $\lambda \to 0^+$.

Let $J \in \mathbb{R}^{m \times n}$ be any real matrix, let $v \in \mathbb{R}^m$, and let $\lambda > 0$. Define the damped least-squares objective $f_\lambda(\dot\theta)$ on $\mathbb{R}^n$ and the damped operator $J_\lambda^+ \in \mathbb{R}^{n \times m}$ by

$$
f_\lambda(\dot\theta) = \|J\dot\theta - v\|_2^2 + \lambda^2 \|\dot\theta\|_2^2,
$$

and

$$
J_\lambda^+ = J^\top (J J^\top + \lambda^2 I_m)^{-1} = (J^\top J + \lambda^2 I_n)^{-1} J^\top \in \mathbb{R}^{n \times m}.
$$

Then:

1. **Well-posedness and matrix identity.** Both $J J^\top + \lambda^2 I_m$ and $J^\top J + \lambda^2 I_n$ are symmetric positive definite for every $\lambda > 0$, the two formulas for $J_\lambda^+$ coincide, and $\dot\theta_\lambda = J_\lambda^+ v$ is the unique global minimizer of $f_\lambda$.
2. **Uniform singular-value damping bound.** Let $J = U \Sigma V^\top$ be a singular value decomposition with nonzero singular values $\sigma_1 \ge \dots \ge \sigma_r > 0$ ($r = \operatorname{rank} J$). When $r = 0$ ($J = 0$), $J_\lambda^+ = 0$ and $\|J_\lambda^+\|_2 = 0$; when $r \ge 1$,

    $$
    J_\lambda^+ = \sum_{i=1}^r \frac{\sigma_i}{\sigma_i^2 + \lambda^2} v_i u_i^\top, \qquad \|J_\lambda^+\|_2 = \max_{1 \le i \le r} \frac{\sigma_i}{\sigma_i^2 + \lambda^2} \le \frac{1}{2\lambda},
    $$

    so $\|\dot\theta_\lambda\|_2 \le \|v\|_2 / (2\lambda)$, and $J_\lambda^+ u = 0$ for every $u \in (\operatorname{range} J)^\perp$.

3. **Zero-damping limit.** As $\lambda \to 0^+$, $J_\lambda^+ v \to J^\dagger v$, the unique minimum-norm least-squares solution.

**Proof.** For any $x \ne 0$,

$$
x^\top (J^\top J + \lambda^2 I_n) x = \|Jx\|_2^2 + \lambda^2 \|x\|_2^2 > 0,
$$

and similarly $J J^\top + \lambda^2 I_m \succ 0$. The identity $(J^\top J + \lambda^2 I_n) J^\top = J^\top (J J^\top + \lambda^2 I_m)$ implies equality of the two formulas for $J_\lambda^+$. Strict convexity of $f_\lambda$ with gradient $2((J^\top J + \lambda^2 I_n)\dot\theta - J^\top v)$ establishes uniqueness of $\dot\theta_\lambda = J_\lambda^+ v$. Substituting $J = U\Sigma V^\top$ gives $J_\lambda^+ = 0$ for $r = 0$ and weights $\sigma_i/(\sigma_i^2 + \lambda^2)$ for $r \ge 1$; by AM–GM, $\sigma_i^2 + \lambda^2 \ge 2\lambda \sigma_i$, bounding each weight by $1/(2\lambda)$ and giving convergence to $1/\sigma_i$ as $\lambda \to 0^+$, recovering $J^\dagger = \sum_{i=1}^r \sigma_i^{-1} v_i u_i^\top$.

## Depends on

- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)

## Proof depends on

- [Pseudoinverse of a linear map](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/pseudoinverse/moore-penrose-pseudoinverse.md)
- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Existence and uniqueness of the Tikhonov minimizer](../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)

## Sources

- C. W. Wampler, *Manipulator Inverse Kinematic Solutions Based on Vector Formulations and Damped Least-Squares Methods*, IEEE Transactions on Systems, Man, and Cybernetics 16(1) (1986), 93–101, [doi:10.1109/TSMC.1986.289285](https://doi.org/10.1109/TSMC.1986.289285), Sections II–III, Damped least-squares inverse kinematics, pp. 94–99.
- Y. Nakamura and H. Hanafusa, *Inverse Kinematic Solutions With Singularity Robustness for Robot Manipulator Control*, Journal of Dynamic Systems, Measurement, and Control 108(3) (1986), 163–171, [doi:10.1115/1.3143764](https://doi.org/10.1115/1.3143764), Section 2, Singularity-robust inverse, pp. 164–167.
- B. Siciliano, L. Sciavicco, L. Villani, and G. Oriolo, *Robotics: Modelling, Planning and Control*, Springer, 2009, [doi:10.1007/978-1-84628-642-1](https://doi.org/10.1007/978-1-84628-642-1), Chapter 3 (Differential Kinematics and Statics), Damped least-squares inverse.
