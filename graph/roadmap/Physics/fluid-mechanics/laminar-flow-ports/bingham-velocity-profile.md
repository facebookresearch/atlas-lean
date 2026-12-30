# Velocity profile and plug radius of a Bingham fluid in a circular tube

Let $R>0$ be the tube radius, $G>0$ the pressure drop per unit length,
$\tau_y\ge 0$ the yield stress, and $\mu_p>0$ the plastic viscosity.
Let $u\colon[0,R]\to\mathbb R$ be the steady axial velocity at distance
$r$ from the axis. Assume $u$ is continuous on $[0,R]$, differentiable
on $(0,R)$, and satisfies the no-slip condition $u(R)=0$.

Let the shear stress $\tau\colon(0,R)\to\mathbb R$ be differentiable
and bounded near the axis. Assume the
[axial equation of motion](axial-stress-in-a-circular-tube.md) holds,
or equivalently that $\tau(r)=Gr/2$ for $0<r<R$. Suppose the shear rate
$\dot\gamma(r)=-u'(r)$ obeys the Bingham law at every such $r$,

$$
\begin{aligned}
\dot\gamma(r)&=0 &&\text{if }\tau(r)\le\tau_y,\\
\tau(r)&=\tau_y+\mu_p\dot\gamma(r) &&\text{if }\tau(r)>\tau_y.
\end{aligned}
$$

Put $r_p=\min(R,2\tau_y/G)$. Then for every $0\le r\le R$,

$$
u(r)=\frac{G}{4\mu_p}\bigl(R^2-\max(r,r_p)^2\bigr)
-\frac{\tau_y}{\mu_p}\bigl(R-\max(r,r_p)\bigr).
$$

The fluid moves as a rigid plug with constant velocity on $[0,r_p]$.
If $\tau_y=0$ this interval reduces to the axis. If $\tau_y\ge GR/2$
the plug fills the tube and $u$ vanishes everywhere.

## Depends on

- [Shear stress from axial momentum balance in a circular tube](axial-stress-in-a-circular-tube.md)
- [Continuity](../../../Topology/topological-spaces/continuous-map.md)
- [Derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) for real functions

## Proof depends on

- [Shear stress from axial momentum balance in a circular tube](axial-stress-in-a-circular-tube.md) to locate the yield surface
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Product rule for real functions](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)

## Expansion

Check the constant velocity in the plug and the profile in the
yielded annulus separately. Check their values and slopes at an interior
yield surface, and handle the cases $r_p=0$ and $r_p=R$ without
assuming that both intervals have positive length.

## Sources

- The form given here and its proof are derived here.
