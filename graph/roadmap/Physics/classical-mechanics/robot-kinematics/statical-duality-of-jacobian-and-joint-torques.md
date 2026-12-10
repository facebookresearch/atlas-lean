# Statical duality between manipulator Jacobians and joint torques

Under quasi-static equilibrium without joint friction or gravity, conservation of virtual power $\tau^\top \dot\theta = \mathcal{F}_b^\top \mathcal{V}_b$ implies the statical duality relation $\tau = J_b^\top \mathcal{F}_b = J_s^\top \mathcal{F}_s$, and wrenches in $\ker J_b(\theta)^\top$ require zero joint torque.

Consider an $n$-joint open-chain manipulator at configuration $\theta \in \mathbb{R}^n$ with forward kinematics $T(\theta) \in \mathrm{SE}(3)$, body Jacobian $J_b(\theta) \in \mathbb{R}^{6 \times n}$, and space Jacobian $J_s(\theta) \in \mathbb{R}^{6 \times n}$. Suppose the end-effector applies a body wrench $\mathcal{F}_b \in \mathbb{R}^6$ (with equivalent space wrench $\mathcal{F}_s = \mathrm{Ad}_{T(\theta)^{-1}}^\top \mathcal{F}_b$) and joint actuators supply torques $\tau \in \mathbb{R}^n$ balancing virtual power for every virtual joint velocity $\dot\theta \in \mathbb{R}^n$:

$$
\tau^\top \dot\theta = \mathcal{F}_b^\top \mathcal{V}_b.
$$

Then:

1. **Joint-torque map.** The equilibrium joint torques are given identically in body and space representations by

    $$
    \tau = J_b(\theta)^\top \mathcal{F}_b = J_s(\theta)^\top \mathcal{F}_s.
    $$

2. **Orthogonal complementarity.** $\ker J_b(\theta)^\top = (\operatorname{range} J_b(\theta))^\perp$ and $\ker J_s(\theta)^\top = (\operatorname{range} J_s(\theta))^\perp$: a wrench lies in the null space of the transpose Jacobian if and only if it performs zero virtual work on every feasible end-effector twist, so it is resisted structurally with $\tau = 0$.

**Proof.** Substituting $\mathcal{V}_b = J_b(\theta)\dot\theta$ into $\tau^\top \dot\theta = \mathcal{F}_b^\top \mathcal{V}_b$ yields $(\tau - J_b(\theta)^\top \mathcal{F}_b)^\top \dot\theta = 0$ for all $\dot\theta \in \mathbb{R}^n$, hence $\tau = J_b(\theta)^\top \mathcal{F}_b$. Substituting $\mathcal{F}_b = \mathrm{Ad}_{T(\theta)}^\top \mathcal{F}_s$ and $J_s(\theta) = \mathrm{Ad}_{T(\theta)} J_b(\theta)$ gives

$$
J_b(\theta)^\top \mathcal{F}_b = J_b(\theta)^\top \mathrm{Ad}_{T(\theta)}^\top \mathcal{F}_s = \big(\mathrm{Ad}_{T(\theta)} J_b(\theta)\big)^\top \mathcal{F}_s = J_s(\theta)^\top \mathcal{F}_s.
$$

Part 2 is the fundamental theorem of linear algebra for the transpose: $\mathcal{F} \in \ker J^\top$ holds iff $\mathcal{F}^\top J\dot\theta = 0$ for all $\dot\theta \in \mathbb{R}^n$, i.e., $\mathcal{F} \perp \operatorname{range} J$.

## Depends on

- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)

## Proof depends on

- [Body Jacobian and the space-body Jacobian relation](body-jacobian-and-space-body-relation.md)
- [Adjoint representation of SE(3) and wrench transformation](adjoint-representation-and-wrench-transformation.md)

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 5.2, Statics of open chains, p. 190.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 3, Section 3.4.2, End-effector forces, pp. 121–123.
