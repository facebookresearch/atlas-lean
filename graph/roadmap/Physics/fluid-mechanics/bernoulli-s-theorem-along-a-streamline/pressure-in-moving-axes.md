# Pressure in potential flow referred to moving axes

For times $t$ in an interval $I$, consider a classical inviscid liquid flow of constant density $\rho>0$ on a connected open region fixed in three-dimensional inertial space, with pressure $p$ and conservative force $-\nabla\Omega$ per unit mass. Take $p$ and the single-valued potential $\Omega$ differentiable in space. Use a right-handed moving orthonormal frame with origin velocity $U(t)$ and angular velocity $W(t)$ at time $t$. Express all vectors in its instantaneous axes. Write $x$ for position relative to the moving origin.

Suppose the flow is irrotational and the **absolute** fluid velocity $u$ has a single-valued potential $\phi$, so $u=\nabla_x\phi$. Assume Euler's equations hold classically, with finite continuous velocity, finite first spatial derivatives and commuting time and space derivatives of $\phi$. Then for some function $F$ of time alone,

$$
\frac{p}{\rho}=-\left.\frac{\partial\phi}{\partial t}\right|_x-\Omega
-\frac12|u-U|^2+W\cdot(x\times\nabla_x\phi)+F(t).
$$

Here the time derivative holds the moving coordinates fixed. The squared speed subtracts only the translation of the origin; rotation enters separately.

## Depends on

- [Euclidean curl](../rotational-fluid-motion/euclidean-curl.md)
- [Euclidean cross product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [The unsteady Bernoulli equation for potential flow](unsteady-bernoulli-potential-flow.md)
- [Cyclic invariance of the scalar triple product](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-permutation.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 4 and 6, (2), pp. 3–4; Art. 12, (1)–(3), p. 12; Art. 17, (1), p. 17; Art. 20, (5)–(8), pp. 19–20; Art. 68, (7), p. 77 (translating cylinder with the time function retained).
