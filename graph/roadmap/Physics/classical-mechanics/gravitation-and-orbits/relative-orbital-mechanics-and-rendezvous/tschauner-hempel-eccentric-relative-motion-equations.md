# Tschauner–Hempel equations for eccentric relative orbital motion

Changing the independent variable from time to true anomaly $\nu$ and scaling LVLH relative coordinates $(x, y, z)$ by $\rho(\nu)/p = (1 + e\cos\nu)/p$ transforms linearized relative motion about any elliptic Keplerian orbit ($0 \le e < 1$) into the Tschauner–Hempel system $\tilde x'' - 2\tilde y' - \frac{3}{1+e\cos\nu}\tilde x = 0$, $\tilde y'' + 2\tilde x' = 0$, $\tilde z'' + \tilde z = 0$.

Consider a target spacecraft on an elliptic (or circular) Keplerian reference orbit of eccentricity $0 \le e < 1$, semilatus rectum $p = a(1 - e^2) > 0$, specific angular momentum $h = \sqrt{\mu p} > 0$, and orbital radius $r_t(\nu) = p / \rho(\nu)$, where $\rho(\nu) = 1 + e\cos\nu > 0$ for all true anomalies $\nu \in \mathbb{R}$. Define the scaling constant $k = h / p^2 = \sqrt{\mu / p^3} > 0$, so that $\dot\nu = k \rho(\nu)^2$ and $\mu / r_t(\nu)^3 = k^2 \rho(\nu)^3$.

Introduce the dimensionless **Tschauner–Hempel scaled relative coordinates** $(\tilde x, \tilde y, \tilde z)$ as functions of true anomaly $\nu$ (denoting $d/d\nu$ by primes):

$$
\tilde x(\nu) = \frac{\rho(\nu)}{p}\,x(t(\nu)), \qquad \tilde y(\nu) = \frac{\rho(\nu)}{p}\,y(t(\nu)), \qquad \tilde z(\nu) = \frac{\rho(\nu)}{p}\,z(t(\nu)).
$$

**Theorem (Tschauner–Hempel equations).** Linearizing the unforced exact LVLH relative orbital equations about $(x, y, z) = (0, 0, 0)$ along the elliptic reference orbit transforms identically under $(\nu, \tilde x, \tilde y, \tilde z)$ into the periodic linear system

$$
\tilde x'' - 2\tilde y' - \frac{3}{1 + e\cos\nu}\tilde x = 0, \qquad \tilde y'' + 2\tilde x' = 0, \qquad \tilde z'' + \tilde z = 0.
$$

In particular:

1. For $e = 0$ ($\rho \equiv 1$, $\nu = nt$), the Tschauner–Hempel system reduces identically to the dimensionless Clohessy–Wiltshire equations.
2. For every $0 \le e < 1$, the out-of-plane coordinate $\tilde z(\nu)$ obeys the simple harmonic oscillator $\tilde z'' + \tilde z = 0$ independently of $e$, and the in-plane equations admit the exact first integral $\tilde y'(\nu) + 2\tilde x(\nu) = \tilde c$ (constant for all $\nu \in \mathbb{R}$).

## Depends on

- [Eccentricity vector of a state](../two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector.md)
- [Exact nonlinear relative orbital equations in the rotating LVLH frame](nonlinear-relative-orbital-equations-in-lvlh-frame.md)
- [Clohessy–Wiltshire (Hill) linearized relative orbital equations](clohessy-wiltshire-linearized-relative-equations.md)

## Proof depends on

- [Eccentricity vector of a state](../two-body-orbits-vis-viva-impulses-and-the-eccent/eccentricity-vector.md)
- [Exact nonlinear relative orbital equations in the rotating LVLH frame](nonlinear-relative-orbital-equations-in-lvlh-frame.md)

## Sources

- J. Tschauner and P. Hempel, *Rendezvous zu einem in elliptischer Bahn umlaufenden Ziel*, Astronautica Acta 11(2) (1965), 104–109, Section 2 (Derivation of elliptic relative motion equations).
- T. E. Carter, *State transition matrices for terminal rendezvous studies: brief survey and new example*, Journal of Guidance, Control, and Dynamics 21(1) (1998), 148–155, [doi:10.2514/2.4211](https://doi.org/10.2514/2.4211), Section II.
- K. T. Alfriend, S. R. Vadali, P. Gurfil, J. P. How, and L. S. Breger, *Spacecraft Formation Flying: Dynamics, Control and Navigation*, Butterworth-Heinemann / Elsevier, 2010, [doi:10.1016/C2009-0-17485-8](https://doi.org/10.1016/C2009-0-17485-8), Section 5.4 (Tschauner–Hempel equations).
