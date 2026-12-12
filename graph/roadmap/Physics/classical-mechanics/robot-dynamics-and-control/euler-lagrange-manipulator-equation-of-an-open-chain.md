# Euler–Lagrange manipulator equation of an open chain

For an $n$-joint rigid open-chain manipulator with kinetic energy $\frac{1}{2}\dot q^\top M(q)\dot q$ and potential energy $V(q)$, the Euler–Lagrange equations reduce to the standard manipulator equation $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$, where $C(q, \dot q)$ is built from the Christoffel symbols of $M(q)$ and $g(q) = \nabla V(q)$.

Consider an $n$-link rigid open chain with generalized joint coordinates $q \in \mathbb{R}^n$, link body Jacobians $J_{b,i}(q) \in \mathbb{R}^{6 \times n}$ ($C^1$ in $q$), constant link spatial inertias $\mathcal{G}_i \succ 0$ ($i = 1, \dots, n$), $C^1$ potential energy $V : \mathbb{R}^n \to \mathbb{R}$, and generalized joint actuation forces $\tau \in \mathbb{R}^n$. Define the **manipulator mass matrix**

$$
M(q) = \sum_{i=1}^n J_{b,i}(q)^\top \mathcal{G}_i J_{b,i}(q) \in \mathbb{R}^{n \times n},
$$

the **Christoffel symbols of the first kind** and **Coriolis–centrifugal matrix**

$$
\Gamma_{ijk}(q) = \frac{1}{2}\left(\frac{\partial M_{ij}}{\partial q_k} + \frac{\partial M_{ik}}{\partial q_j} - \frac{\partial M_{jk}}{\partial q_i}\right), \qquad C_{ij}(q, \dot q) = \sum_{k=1}^n \Gamma_{ijk}(q)\,\dot q_k,
$$

and the **potential-force vector** $g(q) = \nabla V(q) \in \mathbb{R}^n$. Then for the Lagrangian $L(q, \dot q) = \frac{1}{2}\dot q^\top M(q)\dot q - V(q)$, the Euler–Lagrange equations are equivalent along every $C^2$ trajectory $q(t)$ to

$$
M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau.
$$

**Proof.** Summing the rigid-body kinetic energies over all links gives

$$
T(q, \dot q) = \sum_{i=1}^n \frac{1}{2} \mathcal{V}_{b,i}^\top \mathcal{G}_i \mathcal{V}_{b,i} = \frac{1}{2}\dot q^\top M(q)\dot q
$$

with $M(q)^\top = M(q)$. Since $V$ does not depend on $\dot q$, $\frac{\partial L}{\partial \dot q_i} = \sum_j M_{ij}(q)\dot q_j$ and

$$
\frac{\partial L}{\partial q_i} = \frac{1}{2}\sum_{j,k=1}^n \frac{\partial M_{jk}}{\partial q_i}\dot q_j \dot q_k - \frac{\partial V}{\partial q_i}.
$$

Differentiating $\frac{\partial L}{\partial \dot q_i}$ along $q(t)$ yields

$$
\frac{d}{dt}\frac{\partial L}{\partial \dot q_i} = \sum_{j=1}^n M_{ij}\ddot q_j + \sum_{j,k=1}^n \frac{\partial M_{ij}}{\partial q_k}\dot q_j \dot q_k.
$$

Symmetrizing the quadratic velocity sum in $(j, k)$ replaces $\frac{\partial M_{ij}}{\partial q_k}\dot q_j \dot q_k$ by its symmetric average in $(j, k)$. Subtracting $\frac{\partial L}{\partial q_i}$ gives

$$
\sum_{j=1}^n M_{ij}\ddot q_j + \sum_{j,k=1}^n \Gamma_{ijk}\dot q_k \dot q_j + \frac{\partial V}{\partial q_i} = \tau_i,
$$

which is $M(q)\ddot q + C(q, \dot q)\dot q + g(q) = \tau$.

## Depends on

- [First-kind Christoffel symbols of a mass matrix](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel.md)
- [Christoffel correction matrix](../../../Analysis/control-theory/mechanical-systems-and-passivity/christoffel-matrix.md)
- [Rate of change of a mass matrix along a velocity](../../../Analysis/control-theory/mechanical-systems-and-passivity/mass-matrix-rate.md)
- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Proof depends on

- [Spatial inertia matrix and rigid-body kinetic energy](spatial-inertia-matrix-and-rigid-body-kinetic-energy.md)
- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Background

- [The forward dynamics of a robot as a control-affine state-space system](the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md): state-space rewrite after inverting $M(q)$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, [doi:10.1017/9781316661239](https://doi.org/10.1017/9781316661239), Section 8.1.2 (Lagrangian formulation of open-chain dynamics).
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 4, Sections 4.3.1–4.3.3, Proposition 4.3 (Section 4.3.3, p. 176).
