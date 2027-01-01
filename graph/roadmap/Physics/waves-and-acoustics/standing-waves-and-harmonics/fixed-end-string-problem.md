# Fixed-end string problem with prescribed displacement and velocity

Let $L>0$ be the length of a string and $a>0$ its wave speed. For real initial profiles $f$ and $g$ on $(0,L)$, the fixed-end problem asks for the transverse displacement $u(x,t)$ governed by

$$u_{tt}=a^2u_{xx}\qquad(0<x<L,\ t>0),$$

with stationary endpoints $u(0,t)=u(L,t)=0$ for $t>0$. In the interior the initial displacement is $u(x,0)=f(x)$ and the initial velocity is $u_t(x,0)=g(x)$, the derivative from the right in $t$ at $t=0$.

The displacement is required to be continuous on $0\le x\le L$, $t>0$, including both ends of the string. At every point with $0<x<L$ and $t>0$ the first derivatives $u_x$ and $u_t$ and the second derivatives along the same axis, $u_{xx}$ and $u_{tt}$, must exist. The displacement of a plucked string obtained by reflection has no $u_x$ along the path of its corner, so it solves the problem only in a weaker sense.

## Expansion

Statement prerequisites:

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): take the indicated derivatives with the other coordinate fixed, each second derivative as the derivative of the first along the same axis; the initial velocity is the time derivative from the right at $t=0$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §4.7, pp. 243–244, especially equation (4.13); §4.8, equations (4.15)–(4.16), p. 252.
