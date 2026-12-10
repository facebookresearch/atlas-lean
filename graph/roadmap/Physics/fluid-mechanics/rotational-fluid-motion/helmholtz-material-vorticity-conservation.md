# Helmholtz third theorem and Beltrami barotropic vorticity transport

In an inviscid barotropic fluid under a conservative body force, the specific vorticity $\boldsymbol{\omega}/\rho$ satisfies the Beltrami stretching equation, so vortex lines move as material lines and every material vortex tube preserves its strength in time.

**Theorem (Helmholtz III & Beltrami).** Let $U \subseteq \mathbb{R}^3$ and $J \subseteq \mathbb{R}$ be open, and let $(\mathbf{u}, \rho, p) \in C^2(U\times J)$ with $\rho > 0$ satisfy the inviscid compressible Euler equations with conservative body force $-\nabla\Phi$ and barotropic equation of state $p = P(\rho)$ ($P \in C^2$):

$$
\frac{\partial\rho}{\partial t} + \nabla\cdot(\rho\mathbf{u}) = 0, \qquad \frac{\partial\mathbf{u}}{\partial t} + (\mathbf{u}\cdot\nabla)\mathbf{u} = -\frac{\nabla p}{\rho} - \nabla\Phi.
$$

**1. Beltrami vorticity-transport equation.** The vorticity $\boldsymbol{\omega} = \nabla\times\mathbf{u}$ satisfies

$$
\frac{D}{Dt}\left(\frac{\boldsymbol{\omega}}{\rho}\right) = \left(\frac{\boldsymbol{\omega}}{\rho}\cdot\nabla\right)\mathbf{u}, \qquad \text{where } \frac{D}{Dt} = \frac{\partial}{\partial t} + \mathbf{u}\cdot\nabla.
$$

**2. Cauchy vorticity formula and material transport (Helmholtz III).** Let $X(t, \mathbf{a})$ be the Lagrangian flow map ($\partial_t X = \mathbf{u}(X, t)$, $X(t_0, \mathbf{a}) = \mathbf{a}$) with deformation gradient $F(t, \mathbf{a}) = D_{\mathbf{a}} X(t, \mathbf{a})$. Then along every particle path remaining in $U$,

$$
\frac{\boldsymbol{\omega}(X(t, \mathbf{a}), t)}{\rho(X(t, \mathbf{a}), t)} = F(t, \mathbf{a})\,\frac{\boldsymbol{\omega}(\mathbf{a}, t_0)}{\rho(\mathbf{a}, t_0)}.
$$

Consequently, any curve that is a vortex line at $t = t_0$ remains a vortex line for all $t$ while in $U$, any material vortex tube remains a vortex tube, and its strength $\Gamma$ is constant in time.

## Context

Dynamical half of Helmholtz's vortex theory, showing how barotropy ($\nabla\rho \times \nabla p = 0$) eliminates baroclinic vorticity generation and locks vortex lines to fluid particles.

## Depends on

- [Kelvin's circulation theorem](kelvin-s-circulation-theorem.md)
- [The vorticity equation of an ideal incompressible fluid](vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Helmholtz first and second vorticity theorems for vortex tubes](helmholtz-vortex-tube-strength-invariance.md)

## Proof depends on

None.

## Expansion

Because $p = P(\rho)$, $\rho^{-1}\nabla p = \nabla h(\rho)$ is a pure gradient, so taking the curl of the Euler equation gives

$$
\frac{D\boldsymbol{\omega}}{Dt} = (\boldsymbol{\omega}\cdot\nabla)\mathbf{u} - \boldsymbol{\omega}(\nabla\cdot\mathbf{u}).
$$

Combining this with continuity $\frac{D\rho}{Dt} = -\rho(\nabla\cdot\mathbf{u})$ yields Beltrami's law. Since an infinitesimal material vector $\delta\mathbf{x}(t) = F(t,\mathbf{a})\delta\mathbf{a}$ solves the same linear ODE $d(\delta\mathbf{x})/dt = (\delta\mathbf{x}\cdot\nabla)\mathbf{u}$, uniqueness of ODE solutions gives Cauchy's formula.

## Sources

- H. Helmholtz, "Über Integrale der hydrodynamischen Gleichungen, welche den Wirbelbewegungen entsprechen", *Journal für die reine und angewandte Mathematik* 55, 25–55 (1858), [doi.org](https://doi.org/10.1515/crll.1858.55.25).
- G. K. Batchelor, *An Introduction to Fluid Dynamics* (Cambridge University Press, 1967), Section 5.3, pp. 273–278, [Cambridge Core](https://doi.org/10.1017/CBO9780511800955).
- A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow* (Cambridge University Press, 2002), Proposition 1.8, pp. 17–21, [doi.org](https://doi.org/10.1017/CBO9780511613203).
