# Parker transonic stellar wind

An isothermal corona cannot be in hydrostatic equilibrium with a vanishing pressure at infinity, so it must expand. Parker showed that among the steady spherically symmetric outflows exactly one, the wind, starts subsonically at the base, passes through a critical point and becomes supersonic, with pressure tending to zero at large radius.

Setting: Newtonian gravity of a star of mass $M>0$; an isothermal ideal gas with constant sound speed $c>0$, $P = c^2\rho$; steady radial outflow with velocity $v(r)>0$ and density $\rho(r)>0$ for $r>0$; viscosity, heat conduction, rotation and magnetic fields neglected; $G$ is Newton's constant; set $r_c = GM/(2c^2)$.

**Theorem (Parker 1958).** Smooth steady solutions satisfy $\rho v r^2 = \text{const}$ and

$$
\frac{v^2}{c^2} - \ln\frac{v^2}{c^2} = 4\ln\frac{r}{r_c} + \frac{4r_c}{r} + C
$$

for a constant $C$. The point $(r,v) = (r_c,c)$ is a saddle point of the flow equation and corresponds to $C = -3$; exactly two solution curves pass through it. Exactly one solution, the transonic wind, has $v< c$ for $r< r_c$, $v>c$ for $r>r_c$ and $v$ increasing; it satisfies

$$
v(r) \sim 2c\sqrt{\ln(r/r_c)}, \qquad \rho(r) \to 0, \qquad P(r) \to 0 \qquad (r\to\infty).
$$

Every everywhere-subsonic solution (breeze) satisfies $v = O(r^{-2})$ and $P(r) \to P_\infty > 0$ as $r\to\infty$.

## Depends on

- [Bernoulli's theorem along a streamline](../../fluid-mechanics/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)

## Proof depends on

- [Bernoulli's theorem along a streamline](../../fluid-mechanics/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md)
- [Bondi spherical transonic accretion](bondi-spherical-transonic-accretion.md)

## Expansion

1. Write the steady isothermal Euler system and derive

    $$
    \left(v - \frac{c^2}{v}\right)\frac{dv}{dr} = \frac{2c^2}{r} - \frac{GM}{r^2}.
    $$

2. Integrate exactly to obtain the first integral above and evaluate $C$ at the critical point.
3. Linearize the associated autonomous planar system at $(r_c,c)$ and prove it is a saddle.
4. Classify the level sets of the first integral by the value of $C$: subsonic breezes, supersonic branches, double-valued curves and the two critical curves.
5. Derive the asymptotics of the wind and the breeze from the first integral, and deduce the limiting pressure from $P = c^2\rho$ and mass conservation.

## Sources

- E. N. Parker, "Dynamics of the interplanetary gas and magnetic fields", The Astrophysical Journal 128 (1958), 664, doi:10.1086/146579. The isothermal wind equation, its critical point and the selection of the transonic solution.
