# Wall compatibility between pressure gradient and velocity curvature

Let $(u,v)$ solve the steady two-dimensional [Prandtl equations](prandtl-laminar-boundary-layer-equations.md) classically for $x$ in an open interval $I\subseteq\mathbb R$ along a stationary wall and normal distance $y>0$. Take constant density $\rho>0$ and kinematic viscosity $\nu>0$, and put $\mu=\rho\nu$. Let $U_e$ be the positive, continuously differentiable outer speed and $p$ the pressure, with $p'=-\rho U_e U_e'$ on $I$.

Assume that the tangential and normal velocities $u,v$ vanish at $y=0$ and that $u(x,y)\to U_e(x)$ as $y\to\infty$. Take $u,v,\partial_x u,\partial_y u$ and $\partial_{yy}u$ continuous up to the wall, with normal derivatives there taken from the fluid side.

Then at each $x\in I$ the tangential velocity profile satisfies the **wall compatibility condition**

$$
\mu\,\partial_{yy}u(x,0)=p'(x).
$$

Thus its second derivative at the wall is positive where pressure rises downstream, negative where pressure falls and zero where $p'(x)=0$.

## Depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)

## Proof depends on

None.

## Sources

- H. Schlichting, [*Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*](https://ntrs.nasa.gov/citations/20040021320), NACA Technical Memorandum 1217 (April 1949), Chapter VIII, equations (8.3)–(8.4), p. 47, and (8.6) with the sign discussion, p. 49; Figures 26–27, p. 137.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF version dated 10 June 2026, §3.5.1, wall data and equation (3.36), p. 96, and equations (3.40)–(3.41), pp. 97–98.
