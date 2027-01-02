# Gauss variational equations for perturbed osculating Keplerian elements

Under a disturbing acceleration $a_d = (a_r, a_\theta, a_h)^\top$ resolved in the LVLH frame, the osculating Keplerian elements $(a, e, i, \Omega, \omega, M)$ of a non-circular, inclined elliptic orbit ($0 < e < 1$, $\sin i \neq 0$) evolve according to Gauss's planetary variational equations.

Consider a spacecraft in a perturbed two-body orbit $\ddot r = -\frac{\mu}{\|r\|^3} r + a_d(t)$ ($\mu > 0$) whose instantaneous osculating Keplerian elements $(a, e, i, \Omega, \omega, M)$ satisfy $a > 0$, $0 < e < 1$, and $\sin i \neq 0$, with true anomaly $\nu$, argument of latitude $u = \omega + \nu$, orbital radius $r = p/(1 + e\cos\nu)$, semilatus rectum $p = a(1 - e^2)$, mean motion $n = \sqrt{\mu/a^3}$, and specific angular momentum $h = \sqrt{\mu p}$. Resolve the perturbing acceleration in the instantaneous LVLH frame as $a_d = a_r \hat e_r + a_\theta \hat e_\theta + a_h \hat e_h$.

**Theorem (Gauss's planetary variational equations).** Along every $C^1$ perturbed trajectory remaining in the regular element domain ($a > 0$, $0 < e < 1$, $\sin i \neq 0$), the osculating elements satisfy

$$
\begin{aligned}
\dot a &= \frac{2 a^2}{h}\left(e\sin\nu\,a_r + \frac{p}{r} a_\theta\right), \\
\dot e &= \frac{1}{h}\Bigl(p\sin\nu\,a_r + \bigl((p + r)\cos\nu + r e\bigr)a_\theta\Bigr), \\
\dot i &= \frac{r\cos u}{h}\,a_h, \qquad \dot\Omega = \frac{r\sin u}{h\sin i}\,a_h, \\
\dot\omega &= \frac{1}{h e}\bigl(-p\cos\nu\,a_r + (p + r)\sin\nu\,a_\theta\bigr) - \frac{r\sin u\cos i}{h\sin i}\,a_h, \\
\dot M &= n + \frac{b}{a h e}\bigl((p\cos\nu - 2 r e)\,a_r - (p + r)\sin\nu\,a_\theta\bigr),
\end{aligned}
$$

where $b = a\sqrt{1 - e^2}$ is the semi-minor axis.

## Expansion

Decomposing Gauss's variational equations into ready concept pages requires:

1. **Osculating element map and velocity-impulse partials.** Define the smooth local change of coordinates (using local branches of the angles) from $(r, v)$ to $(a, e, i, \Omega, \omega, M)$ on the regular elliptic domain ($a > 0$, $0 < e < 1$, $\sin i \neq 0$) and compute the derivatives of energy $E = -\mu/(2a)$, angular momentum $h = r \times v$, node vector $n_{\mathrm{node}} = \hat e_z \times h$, and eccentricity vector $\mathbf{e} = (v \times h)/\mu - r/\|r\|$ with respect to an instantaneous velocity perturbation $\delta v = a_d\,dt$.
2. **In-plane element rates ($\dot a, \dot e, \dot\omega, \dot M$).** Project $\dot h = r \times a_d$ and $\dot{\mathbf{e}}$ onto the perifocal and LVLH frames to obtain the exact radial and transverse coefficients for $\dot a, \dot e, \dot\omega$, and differentiate Kepler's equation to obtain $\dot M$.
3. **Out-of-plane element rates ($\dot i, \dot\Omega$).** Differentiate $\cos i = \hat e_z \cdot \hat e_h$ and a local branch of the angle $\Omega = \arg(n_{\mathrm{node}})$ of the node vector in the reference plane (its tangent is undefined where $(n_{\mathrm{node}})_x = 0$) using $\dot h = r a_\theta \hat e_h - r a_h \hat e_\theta$ to derive $\dot i$ and $\dot\Omega$.

## Depends on

- [Vis-viva equation for a state of negative energy](../two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)
- [Eccentricity vector of a state](../two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector.md)
- [Ascending-node vector n = k × h](../two-body-orbits-vis-viva-impulses-and-the-eccent/node-vector.md)
- [Rotating Local-Vertical Local-Horizontal (Hill) orbital reference frame](lvlh-hill-rotating-reference-frame.md)

## Proof depends on

- [Vis-viva equation for a state of negative energy](../two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)
- [Eccentricity vector of a state](../two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector.md)
- [Ascending-node vector n = k × h](../two-body-orbits-vis-viva-impulses-and-the-eccent/node-vector.md)

## Sources

- R. H. Battin, *An Introduction to the Mathematics and Methods of Astrodynamics*, Revised Edition, AIAA, 1999, [doi:10.2514/4.861543](https://doi.org/10.2514/4.861543), Section 10.4 (Gauss's form of the variational equations).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 12.4, Eqs. (12.82)–(12.87).
- D. A. Vallado, *Fundamentals of Astrodynamics and Applications*, 4th edition, Microcosm Press, 2013, Section 9.3 (Gauss's variational equations).
