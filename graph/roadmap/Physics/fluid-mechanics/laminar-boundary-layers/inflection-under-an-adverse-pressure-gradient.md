# Inflection of the velocity profile under an adverse pressure gradient

Consider a classical solution $(u,v)$ of the steady two-dimensional [Prandtl equations](prandtl-laminar-boundary-layer-equations.md) for $x$ in an open wall interval $I\subseteq\mathbb R$ and normal distance $y>0$. The density and viscosity are positive constants. The tangential and normal velocities $u,v$ vanish on the stationary wall and $u(x,y)\to U_e(x)$ as $y\to\infty$, where the outer speed $U_e$ is positive and continuously differentiable. Assume $u,v,\partial_x u,\partial_y u$ and $\partial_{yy}u$ are continuous up to $y=0$, taking normal derivatives there from the fluid side.

Fix $x\in I$. Suppose the pressure gradient is **adverse** at $x$: the pressure $p$ satisfies $p'(x)>0$, so the outer flow decelerates there, $U_e'(x)<0$. Then the profile $y\mapsto u(x,y)$ has an inflection in the following sense: there are distances $0<y_i<y_1$ with

$$
\partial_{yy}u(x,0)>0,\qquad
\partial_{yy}u(x,y_i)=0,\qquad
\partial_{yy}u(x,y_1)<0.
$$

## Depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md): the flow and its relation between pressure and outer speed.

## Proof depends on

- [Wall compatibility between pressure gradient and velocity curvature](wall-compatibility-pressure-gradient.md): the positive second derivative at the wall.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): applied to the profile and its slope to locate negative curvature away from the wall.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): applied to the negative of the continuous second derivative between $0$ and $y_1$.

## Remarks

The source's claims beyond the statement above. In Schlichting's physical description, the profile at a [separation point](steady-boundary-layer-separation.md) also has an inflection. Schlichting places separation only in regions of decelerating outer flow and notes that locating it requires solving for the layer (Chapter VIII, p. 49, discussion of (8.5)–(8.6) and Figures 25–27, pp. 136–137).

## Sources

- H. Schlichting, [*Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*](https://ntrs.nasa.gov/citations/20040021320), NACA Technical Memorandum 1217 (April 1949), Chapter VIII, equations (8.3)–(8.4), p. 47; equation (8.6) and the inflection argument, p. 49; Figure 27, p. 137.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF version dated 10 June 2026, §3.5.1, equation (3.41), p. 98, and §3.5.4, pp. 107–108, on the pressure gradient and deceleration.
