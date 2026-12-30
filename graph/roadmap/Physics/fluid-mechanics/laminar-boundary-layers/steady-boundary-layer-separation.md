# Separation point of a steady laminar boundary layer

In steady two-dimensional laminar flow, the **separation point** marks the switch from forward to reversed motion next to a stationary wall. The wall shear vanishes there.

Let $x$ increase downstream along the wall, following the outer flow, and let $y \ge 0$ measure distance into the fluid along the normal. For $x$ in an open interval $I \subseteq \mathbb R$, let $u(x,y)$ be the tangential velocity, with no slip $u(x,0)=0$ and a right derivative $\partial_y u(x,0)$. Write $\tau_w(x)=\mu\,\partial_y u(x,0)$ for the wall shear stress, where $\mu>0$ is the dynamic viscosity.

In the profile description of separation, $x_s\in I$ is a separation point when

$$
\partial_y u(x_s,0)=0
$$

and the near-wall velocity reverses across $x_s$. Precisely, for some $\delta>0$ with $(x_s-\delta,x_s+\delta)\subseteq I$,

- for $x_s-\delta<x<x_s$, $u(x,y)>0$ for sufficiently small $y>0$;
- for $x_s<x<x_s+\delta$, $u(x,y)<0$ for sufficiently small $y>0$.

The distance over which the sign holds may depend on $x$.

## Depends on

- [Von Kármán momentum integral equation and Blasius flat-plate skin friction](von-karman-momentum-integral-and-blasius-skin-friction.md): the convention for $\tau_w$.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Schlichting illustrates a positive wall slope upstream and a negative one downstream (Figure 25(c), p. 136), and limits the attached-layer approximation to the flow before separation (Chapter VIII, p. 48, item 5). Dalibard and Masmoudi study the **Goldstein singularity** in the [Prandtl model](prandtl-laminar-boundary-layer-equations.md) with unit adverse pressure gradient (problem (P), p. 190). For increasing inlet profiles satisfying (H1)–(H3), with the bounds in these hypotheses fixed and the positive inlet wall slope sufficiently small, Oleinik's solution has a finite maximal streamwise endpoint $x_{\ast}>0$ (§1.2, pp. 191–193). Their Theorem 1 describes the approach from upstream: $\partial_y u(x,0)\sim C\sqrt{x_{\ast}-x}$ as $x\uparrow x_{\ast}$, where the inlet profile determines the positive coefficient $C$ (§1.2, pp. 191–193). For an example among the [Falkner–Skan solutions for an adverse pressure gradient](falkner-skan-solutions-for-an-adverse-pressure-gradient.md), Tong plots a profile with $u<0$ near the plate for outer speed proportional to $x^m$ with $m=-0.05$; a forward-flow profile occurs at the same exponent (§3.5.3, pp. 102–104).

## Sources

- H. Schlichting, [*Lecture Series "Boundary Layer Theory", Part I: Laminar Flows*](https://ntrs.nasa.gov/citations/20040021320), NACA Technical Memorandum 1217 (April 1949), Chapter VIII, pp. 47–49, equations (8.3) and (8.5), the first footnote on p. 49 and Figure 25(b–c), p. 136.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), University of Cambridge lecture notes, PDF version dated 10 June 2026, §3.5.3, equation (3.47) and the reverse-flow example, pp. 102–104; §3.5.4, pp. 107–108, Figure 17 and the wall-slope condition.
- A.-L. Dalibard and N. Masmoudi, [*Separation for the stationary Prandtl equation*](https://pmihes.centre-mersenne.org/item/10.1007/s10240-019-00110-z.pdf), *Publications Mathématiques de l’IHÉS* (2019), abstract, p. 187; §1.1, Proposition 1.1, problem (P) and (1.3), pp. 189–190; §1.2, maximal endpoint, hypotheses (H1)–(H3) and Theorem 1, pp. 191–193.
