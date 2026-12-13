# Strain flow past a rigid ball in $\mathbb R^d$

For a rigid ball held free of force and torque in a pure straining Stokes flow, the disturbance flow is explicit, and it is the same as the flow obtained by fixing the velocity on the sphere.

Let $d \ge 2$, let $B$ be the unit ball of $\mathbb R^d$ with outer unit normal $\nu$ on $\partial B$, and keep the notation $\mathbb M_0^{\mathrm{sym}}$ and $D(\psi)$ of the page [effective viscosity tensor of a suspension of rigid particles](../effective-viscosity-tensor-of-a-rigid-suspension.md). For a velocity $u$ and a pressure $\Sigma$ write $\sigma(u, \Sigma) = 2D(u) - \Sigma\,\mathrm{Id}$.

*The rigid-ball problem.* For $E \in \mathbb M_0^{\mathrm{sym}}$, consider the decaying velocity field $\tilde\psi_E^\circ$ with pressure $\tilde\Sigma_E^\circ$ solving

$$
-\Delta\tilde\psi_E^\circ + \nabla\tilde\Sigma_E^\circ = 0 \ \text{ and } \ \operatorname{div}\tilde\psi_E^\circ = 0 \ \text{ in } \mathbb R^d \setminus B, \qquad D(\tilde\psi_E^\circ + Ex) = 0 \ \text{ in } B,
$$

$$
\int_{\partial B}\sigma(\tilde\psi_E^\circ + Ex, \tilde\Sigma_E^\circ)\,\nu = 0, \qquad \int_{\partial B}\Theta x\cdot\sigma(\tilde\psi_E^\circ + Ex, \tilde\Sigma_E^\circ)\,\nu = 0 \ \text{ for every skew-symmetric } \Theta,
$$

that is, the ball moves rigidly and feels no net force or torque.

**Statement.** The unique decaying solution of this problem coincides on $\mathbb R^d \setminus B$ with the unique decaying solution of the Dirichlet problem

$$
-\Delta\tilde\psi_E^\circ + \nabla\tilde\Sigma_E^\circ = 0 \ \text{ and } \ \operatorname{div}\tilde\psi_E^\circ = 0 \ \text{ in } \mathbb R^d \setminus B, \qquad \tilde\psi_E^\circ = -Ex \ \text{ on } \partial B,
$$

and for $|x| \ge 1$ it is given by

$$
\tilde\psi_E^\circ(x) = -\frac{d+2}{2}\,\frac{(x\cdot Ex)\,x}{|x|^{d+2}} - \frac12\Big(2\,\frac{Ex}{|x|^{d+2}} - (d+2)\,\frac{(x\cdot Ex)\,x}{|x|^{d+4}}\Big), \qquad \tilde\Sigma_E^\circ(x) = -(d+2)\,\frac{x\cdot Ex}{|x|^{d+2}}.
$$

See also on main: [Effective viscosity of a dilute suspension of rigid spheres](../effective-viscosity-of-a-dilute-suspension-of-spheres.md), whose Expansion writes this field for d = 3.

See also on main: [Stokes flow past a sphere](../../stokes-settling-velocity/stokes-flow-past-a-sphere.md), the flow past a translating sphere.

## Depends on

- [Effective viscosity tensor of a suspension of rigid particles](../effective-viscosity-tensor-of-a-rigid-suspension.md)

## Proof depends on

None.

## Sources

- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society 7, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7): Section 2.6, p. 42 (the d-dimensional formulas written there, stated as well known, citing É. Guazzelli and J. F. Morris, *A Physical Introduction to Suspension Dynamics*, Cambridge University Press (2012), Section 2.1.3, not read first-hand).
