# Schweighart–Sedwick constant-coefficient J2-perturbed linear relative motion model

The in-plane Schweighart–Sedwick model is defined as a constant-coefficient $J_2$-modified linear relative motion system parameterized by the dimensionless oblateness factor $s = \frac{3 J_2 R^2}{8 r_0^2}(1 + 3\cos(2 i_{\mathrm{ref}}))$ and shifted orbital rate $c = \sqrt{1 + s}$.

Consider two neighboring spacecraft near a circular reference orbit of radius $r_0 > 0$, inclination $i_{\mathrm{ref}}$, and Keplerian mean motion $n = \sqrt{\mu / r_0^3} > 0$ about an oblate body with equatorial radius $R > 0$ and oblateness coefficient $J_2 \ge 0$ satisfying $1 + s > 0$, where the **Schweighart–Sedwick oblateness parameters** are

$$
s = \frac{3 J_2 R^2}{8 r_0^2}\bigl(1 + 3\cos(2 i_{\mathrm{ref}})\bigr), \qquad c = \sqrt{1 + s} > 0.
$$

In the $J_2$-precessing reference LVLH frame rotating at mean argument-of-latitude rate $n c$ with nodal regression matched to the reference orbit, the **in-plane Schweighart–Sedwick constant-coefficient linear relative motion equations** for the inter-satellite separation $(x, y)$ with differential specific control acceleration $(a_x, a_y)$ are (Schweighart & Sedwick 2002, Sections II–III)

$$
\ddot x - 2(nc)\dot y - (5c^2 - 2)n^2 x = a_x, \qquad \ddot y + 2(nc)\dot x = a_y.
$$

When $J_2 = 0$, we have $s = 0$, $c = 1$, and $5c^2 - 2 = 3$, recovering the unperturbed in-plane Clohessy–Wiltshire equations identically.

## Depends on

- [J2 perturbing acceleration of an axially symmetric body](../lipschitz-bounds-for-the-inverse-square-field/j2-accel.md)
- [Clohessy–Wiltshire (Hill) linearized relative orbital equations](clohessy-wiltshire-linearized-relative-equations.md)
- [First-order J2 secular nodal regression and apsidal precession rates](j2-secular-nodal-and-apsidal-precession-rates.md)

## Proof depends on

- [J2 perturbing acceleration of an axially symmetric body](../lipschitz-bounds-for-the-inverse-square-field/j2-accel.md)
- [Clohessy–Wiltshire (Hill) linearized relative orbital equations](clohessy-wiltshire-linearized-relative-equations.md)

## Sources

- S. A. Schweighart and R. J. Sedwick, *High-fidelity linearized J2 model for satellite formation flight*, Journal of Guidance, Control, and Dynamics 25(6) (2002), 1073–1080, [doi:10.2514/2.4986](https://doi.org/10.2514/2.4986), Sections II–III.
- K. T. Alfriend, S. R. Vadali, P. Gurfil, J. P. How, and L. S. Breger, *Spacecraft Formation Flying: Dynamics, Control and Navigation*, Butterworth-Heinemann / Elsevier, 2010, [doi:10.1016/C2009-0-17485-8](https://doi.org/10.1016/C2009-0-17485-8), Section 6.4 (Schweighart–Sedwick model).
