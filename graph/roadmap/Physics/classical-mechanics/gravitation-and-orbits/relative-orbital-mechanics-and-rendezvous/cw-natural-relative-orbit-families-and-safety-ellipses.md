# Natural Clohessy–Wiltshire relative orbit families and E/I-vector safety ellipses

In the amplitude–phase parameterization of unforced Clohessy–Wiltshire motion, standard spacecraft proximity geometries are defined by the v-bar station-keeping point, the centered 2:1 relative ellipse, drifting trochoid orbits, and eccentricity/inclination-vector-separated safety ellipses.

For any unforced Clohessy–Wiltshire trajectory with mean motion $n > 0$ and initial state $(x_0, y_0, z_0, \dot x_0, \dot y_0, \dot z_0) \in \mathbb{R}^6$, define the secular invariant $c = 2n x_0 + \dot y_0$, along-track center $y_c = y_0 - 2\dot x_0 / n$, in-plane radial amplitude $A = \sqrt{(x_0 - 2c/n)^2 + (\dot x_0/n)^2} \ge 0$, out-of-plane amplitude $B = \sqrt{z_0^2 + (\dot z_0/n)^2} \ge 0$, and phases $\alpha, \beta \in \mathbb{R}$ satisfying $x_0 - 2c/n = A\cos\alpha$, $\dot x_0/n = -A\sin\alpha$, $z_0 = B\cos\beta$, and $\dot z_0/n = -B\sin\beta$ (chosen arbitrarily when $A = 0$ or $B = 0$), so that

$$
x(t) = \frac{2c}{n} + A\cos(nt + \alpha), \qquad y(t) = y_c - 3c\,t - 2A\sin(nt + \alpha), \qquad z(t) = B\cos(nt + \beta).
$$

Standard relative-motion geometries in rendezvous and formation flying (Fehse 2003, Sections 3.3.3–3.3.5; D'Amico & Montenbruck 2006, Sections II–III) are defined as follows:

1. **V-bar station-keeping point:** $c = 0$, $A = 0$, $B = 0$, yielding the stationary equilibrium $(0, y_c, 0)^\top$ along the target's velocity vector.
2. **Centered 2:1 relative ellipse (football orbit):** $c = 0$, $A > 0$, $y_c = 0$. The projection to the $(x, y)$ orbital plane is an ellipse with radial semi-axis $A$ and along-track semi-axis $2A$; when $B > 0$ the orbit in space may be tilted out of this plane.
3. **Drifting trochoid orbit (including hopping and teardrop arcs):** $c \neq 0$, $A > 0$, combining radial–along-track oscillation with linear along-track drift $-3c\,t$.
4. **Eccentricity/inclination-vector-separated (walking) safety ellipse:** $A > 0$, $B > 0$ with relative phase separation $\Delta\psi = \beta - \alpha$, where parallel or antiparallel relative eccentricity and inclination vectors correspond to $\cos\Delta\psi = 0$ (i.e., $\Delta\psi \equiv \pm\pi/2 \pmod{2\pi}$), yielding the parametric radial–cross-track curve $(x(t), z(t)) = (2c/n + A\cos(nt + \alpha),\; B\cos(nt + \beta))$. It is an ellipse when $\sin\Delta\psi \ne 0$ and a line segment through $(2c/n, 0)$ when $\sin\Delta\psi = 0$.

## Depends on

- [Clohessy–Wiltshire secular drift invariant and bounded 2:1 periodic relative orbit](cw-secular-drift-invariant-and-bounded-periodic-orbit-criterion.md)

## Proof depends on

- [Clohessy–Wiltshire secular drift invariant and bounded 2:1 periodic relative orbit](cw-secular-drift-invariant-and-bounded-periodic-orbit-criterion.md)

## Sources

- W. Fehse, *Automated Rendezvous and Docking of Spacecraft*, Cambridge University Press, 2003, [doi:10.1017/CBO9780511543388](https://doi.org/10.1017/CBO9780511543388), Section 3.3.3–3.3.5 (Football, teardrop, and walking safety-ellipse orbits).
- S. D'Amico and O. Montenbruck, *Proximity operations of formation-flying spacecraft using an eccentricity/inclination vector separation*, Journal of Guidance, Control, and Dynamics 29(3) (2006), 554–563, [doi:10.2514/1.15114](https://doi.org/10.2514/1.15114), Sections II–III (Eccentricity/inclination vector separation and safety ellipse).
