# Alfvén's frozen-in magnetic flux theorem

In a perfectly conducting fluid the magnetic field is transported by the flow: the magnetic flux through every material surface is constant in time, and magnetic field lines move as material lines. Equivalently, the field divided by density is stretched exactly like an infinitesimal material line element.

Setting: a smooth velocity field $u(x,t)$ on a domain $D \subseteq \mathbb{R}^3$ with flow map $\phi_t$ ($\partial_t\phi_t(a) = u(\phi_t(a),t)$, $\phi_0 = \mathrm{id}$); a smooth magnetic field $B(x,t)$ obeying the ideal induction equation

$$
\frac{\partial B}{\partial t} = \nabla\times(u\times B), \qquad \nabla\cdot B = 0,
$$

and a density $\rho>0$ obeying $\partial_t\rho + \nabla\cdot(\rho u) = 0$.

**Theorem (Alfvén 1942).** For every compact oriented smooth surface $S_0 \subset D$ and $S_t = \phi_t(S_0)$,

$$
\frac{d}{dt}\int_{S_t} B\cdot n\,dS = 0 .
$$

Moreover the solution is given by the Cauchy formula

$$
\frac{B_i}{\rho}\big(\phi_t(a),t\big) = \frac{\partial \phi_t^i}{\partial a^j}(a)\,\frac{B_j}{\rho}(a,0),
$$

so every curve tangent to $B(\cdot,0)$ is carried by $\phi_t$ to a curve tangent to $B(\cdot,t)$. Equivalently, the 2-form $\iota_B\,dV$ is invariant: $(\partial_t + \mathcal{L}_u)(\iota_B\,dV) = 0$.

## Depends on

- [Vorticity equation of an ideal incompressible fluid](../../fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Proof depends on

- [Kelvin's circulation theorem](../../fluid-mechanics/rotational-fluid-motion/kelvin-s-circulation-theorem.md)
- [Vorticity equation of an ideal incompressible fluid](../../fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)

## Expansion

1. Define the flow map of a smooth time-dependent vector field and the Jacobian $J = \det D\phi_t$, with $\partial_t J = (\nabla\cdot u)J$.
2. Prove the transport formula for fluxes through moving surfaces, with integrand $\partial_t B - \nabla\times(u\times B) + u\,\nabla\cdot B$.
3. Deduce flux conservation from the induction equation and $\nabla\cdot B = 0$.
4. Rewrite the induction equation as $\frac{D}{Dt}(B/\rho) = (B/\rho\cdot\nabla)u$ using mass conservation.
5. Show that $D\phi_t$ solves the same linear equation and conclude the Cauchy formula by uniqueness for linear ODEs.
6. Identify the result with invariance of a 2-form under the flow, in parallel with the vorticity case.

## Sources

- H. Alfvén, "Existence of electromagnetic-hydrodynamic waves", Nature 150 (1942), 405–406, doi:10.1038/150405d0. Frozen-in field lines in a perfectly conducting fluid.
- H. K. Moffatt, Magnetic Field Generation in Electrically Conducting Fluids, Cambridge University Press, Cambridge, 1978, ISBN 0-521-21640-0. Chapter on the induction equation in a perfect conductor and the Cauchy solution.
