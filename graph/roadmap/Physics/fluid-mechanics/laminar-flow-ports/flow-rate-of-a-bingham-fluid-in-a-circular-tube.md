# Flow rate of a Bingham fluid in a circular tube

Let $R>0$ be the radius of a tube, $G>0$ the pressure drop per unit length, $\tau_y\ge0$ a yield stress and $\mu_p>0$ a plastic viscosity. Let $u\colon[0,R]\to\mathbb R$ be the axial velocity of a steady flow as a function of the distance $r$ from the axis: continuous on $[0,R]$, differentiable on $(0,R)$, with $u(R)=0$ (no slip at the wall). Suppose that at every $r\in(0,R)$ the shear stress $\tau(r)=Gr/2$, which is the momentum balance of a coaxial cylinder of radius $r$, and the shear rate $\dot\gamma(r)=-u'(r)$ satisfy the Bingham law

$$
\dot\gamma(r)=0\ \text{ if }\tau(r)\le\tau_y,\qquad \tau(r)=\tau_y+\mu_p\,\dot\gamma(r)\ \text{ if }\tau(r)>\tau_y .
$$

Let $r_p=\min(R,\,2\tau_y/G)$ and $\xi=2\tau_y/(GR)$. Then

$$
u(r)=\frac{G}{4\mu_p}\bigl(R^2-\max(r,r_p)^2\bigr)-\frac{\tau_y}{\mu_p}\bigl(R-\max(r,r_p)\bigr)\qquad(0\le r\le R),
$$

so the fluid moves as a rigid plug for $r\le r_p$, and the flow rate $Q=2\pi\int_0^R u(r)\,r\,dr$ is

$$
Q=\frac{\pi GR^4}{8\mu_p}\Bigl(1-\frac43\,\xi+\frac13\,\xi^4\Bigr)\ \text{ if }\xi<1,\qquad Q=0\ \text{ if }\xi\ge1 .
$$

For $\tau_y=0$ this is the flow rate of Hagen–Poiseuille flow.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Mean velocity of Hagen–Poiseuille flow](pipe-mean-velocity-eq.md), the case $\tau_y=0$
- [Volumetric flow rate through a pipe](pipe-flow-rate.md)

## Expansion

First compare the formula with E. Buckingham, *On plastic flow through capillary tubes*, Proceedings of the American Society for Testing Materials 21 (1921) (not read; unverified). A good expansion derives the momentum balance $\tau(r)=Gr/2$ from the equations of motion of a steady axial flow.

## Sources

- The formula is known, see the Expansion; the form given here and its proof are derived here.
