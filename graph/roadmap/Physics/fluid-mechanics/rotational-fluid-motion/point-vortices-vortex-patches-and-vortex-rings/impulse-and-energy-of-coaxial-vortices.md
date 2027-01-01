# Axial impulse and energy of coaxial circular vortices

In an incompressible liquid of constant density $\rho>0$ filling $\mathbb R^3$, consider a flow that vanishes at infinity. Let it be axisymmetric about the $x$-axis with no swirl. Write $s$ for distance from the axis, $u,v$ for the axial and outward radial velocities, and $\omega$ for the azimuthal vorticity, with $\omega=\partial_x v-\partial_s u$ almost everywhere. Assume continuous, piecewise smooth velocity, regular on the axis, and bounded vorticity confined to a bounded region. Here piecewise smooth means smooth up to the interfaces from either side, with locally finitely many smooth pieces. Choose the stream function $\psi$ zero on the axis, with $u=-\psi_s/s$, $v=\psi_x/s$ for $s>0$.

The spatial impulse resultant $\mathbf I$ points along the axis or is zero. Its signed axial component $P$ and the kinetic energy $T$ have the following meridional formulas, integrated over $x\in\mathbb R$, $s>0$:

$$
\begin{aligned}
P&=\pi\rho\iint s^2\omega\,dx\,ds,\\
T&=-\pi\rho\iint\psi\omega\,dx\,ds
=2\pi\rho\iint s(su-xv)\omega\,dx\,ds.
\end{aligned}
$$

## Depends on

- [Impulse of a spatial vortex system](impulse-of-a-spatial-vortex-system.md)

## Proof depends on

- [Biot–Savart velocity recovery](../biot-savart-velocity-from-vorticity.md) for the far-field bound via smooth approximations.
- [Gauss divergence theorem (item 1)](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md) on truncated meridional regions.
- [Kinetic energy of a spatial vortex system](kinetic-energy-of-a-spatial-vortex-system.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Ch. VII, Art. 146, (1) and the paragraph on discontinuous vorticity, p. 204; Art. 152, (6), p. 215; Art. 153, (7), p. 218; Art. 161, (1)–(3), pp. 236–237; Art. 162, (1)–(3), p. 239.
