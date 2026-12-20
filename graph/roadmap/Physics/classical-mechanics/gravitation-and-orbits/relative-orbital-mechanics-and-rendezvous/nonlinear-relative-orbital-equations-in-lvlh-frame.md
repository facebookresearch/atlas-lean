# Exact nonlinear relative orbital equations in the rotating LVLH frame

Resolved in the target's rotating LVLH frame $(\hat e_r, \hat e_\theta, \hat e_h)$, the relative position $\rho = (x, y, z)^\top$ of a thrusting chaser spacecraft satisfies exact coupled second-order differential equations combining Coriolis, Euler, centrifugal, and differential inverse-square gravity terms.

Let a target spacecraft follow a non-rectilinear Keplerian orbit $\mathbf{r}_t(t) \in \mathbb{R}^3 \setminus \{0\}$ under central gravitational parameter $\mu > 0$, with scalar radius $r_t(t) = \|\mathbf{r}_t(t)\| > 0$, specific angular-momentum magnitude $h = \|\mathbf{r}_t \times \dot{\mathbf{r}}_t\| > 0$, and true-anomaly rate $\dot\nu(t) = h / r_t(t)^2 > 0$. Let a chaser spacecraft at inertial position $\mathbf{r}_c(t) = \mathbf{r}_t(t) + \rho(t) \neq 0$ experience inverse-square gravity plus a specific control or perturbing acceleration $a_{\mathcal{I}}(t) = a_x(t)\hat e_r(t) + a_y(t)\hat e_\theta(t) + a_z(t)\hat e_h$ with LVLH components $a(t) = (a_x, a_y, a_z)^\top$, obeying $\ddot{\mathbf{r}}_c = -\mu \mathbf{r}_c / \|\mathbf{r}_c\|^3 + a_{\mathcal{I}}$. Write $\rho(t) = x(t)\hat e_r(t) + y(t)\hat e_\theta(t) + z(t)\hat e_h$, and let $r_c(t) = \|\mathbf{r}_c(t)\| = \sqrt{(r_t + x)^2 + y^2 + z^2} > 0$.

**Theorem (Exact nonlinear LVLH relative equations).** Along every $C^2$ trajectory avoiding the attracting primary ($r_c(t) > 0$), the LVLH relative coordinates $(x, y, z)$ satisfy

$$
\ddot x - 2\dot\nu \dot y - \ddot\nu y - \dot\nu^2 x = -\frac{\mu (r_t + x)}{\bigl((r_t + x)^2 + y^2 + z^2\bigr)^{3/2}} + \frac{\mu}{r_t^2} + a_x,
$$

$$
\ddot y + 2\dot\nu \dot x + \ddot\nu x - \dot\nu^2 y = -\frac{\mu y}{\bigl((r_t + x)^2 + y^2 + z^2\bigr)^{3/2}} + a_y,
$$

$$
\ddot z = -\frac{\mu z}{\bigl((r_t + x)^2 + y^2 + z^2\bigr)^{3/2}} + a_z.
$$

## Depends on

- [Inverse-square field (μ/‖r‖³) r, outward for μ > 0](../lipschitz-bounds-for-the-inverse-square-field/inverse-square-field.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)
- [Coriolis and centripetal terms from the frame transport law](../../rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-has-deriv-at.md)
- [Rotating Local-Vertical Local-Horizontal (Hill) orbital reference frame](lvlh-hill-rotating-reference-frame.md)

## Proof depends on

- [Inverse-square field (μ/‖r‖³) r, outward for μ > 0](../lipschitz-bounds-for-the-inverse-square-field/inverse-square-field.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)
- [Coriolis and centripetal terms from the frame transport law](../../rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-has-deriv-at.md)
- [Rotating Local-Vertical Local-Horizontal (Hill) orbital reference frame](lvlh-hill-rotating-reference-frame.md)

## Sources

- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 14.2, Eq. (14.13) (Exact nonlinear relative equations of motion).
- K. T. Alfriend, S. R. Vadali, P. Gurfil, J. P. How, and L. S. Breger, *Spacecraft Formation Flying: Dynamics, Control and Navigation*, Butterworth-Heinemann / Elsevier, 2010, [doi:10.1016/C2009-0-17485-8](https://doi.org/10.1016/C2009-0-17485-8), Section 5.1.
