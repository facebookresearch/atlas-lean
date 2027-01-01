# Rotating Local-Vertical Local-Horizontal (Hill) orbital reference frame

The Local-Vertical Local-Horizontal (LVLH, or Hill) frame attached to a non-rectilinear Keplerian target orbit $r_t(t)$ is the right-handed orthonormal triad $(\hat e_r, \hat e_\theta, \hat e_h)$ rotating about the orbit normal $\hat e_h$ at the true-anomaly rate $\dot\nu = \|h_t\| / \|r_t\|^2$.

Let a target spacecraft follow a non-rectilinear two-body Keplerian trajectory $r_t : I \to \mathbb{R}^3 \setminus \{0\}$ under central gravitational parameter $\mu > 0$, obeying $\ddot r_t = -\mu r_t / \|r_t\|^3$ with constant nonzero specific angular momentum $h_t = r_t \times \dot r_t \neq 0$ (magnitude $h = \|h_t\| > 0$).

The **Local-Vertical Local-Horizontal (LVLH)** or **Hill orbital reference frame** $\mathcal{L}(t) = (\hat e_r(t), \hat e_\theta(t), \hat e_h)$ centered at $r_t(t)$ is the right-handed orthonormal basis defined by

$$
\hat e_r(t) = \frac{r_t(t)}{\|r_t(t)\|}, \qquad \hat e_h = \frac{h_t}{\|h_t\|}, \qquad \hat e_\theta(t) = \hat e_h \times \hat e_r(t).
$$

Here $\hat e_r$ points radially outward from the attracting primary (R-bar), $\hat e_h$ is constant along the target orbit normal (cross-track / H-bar), and $\hat e_\theta$ completes the right-handed triad in the orbital plane, in the direction of increasing orbital angle (along-track / V-bar). It is parallel to the velocity exactly when the radial speed is zero, so at all times on a circular orbit.

The angular velocity of $\mathcal{L}(t)$ relative to the inertial frame is

$$
\omega_{\mathcal{L}}(t) = \dot\nu(t)\,\hat e_h, \qquad \dot\nu(t) = \frac{h}{\|r_t(t)\|^2} > 0,
$$

with angular acceleration $\dot\omega_{\mathcal{L}}(t) = \ddot\nu(t)\,\hat e_h = -\frac{2\dot r(t)}{r(t)}\dot\nu(t)\,\hat e_h$, where $r(t) = \|r_t(t)\|$ denotes the scalar orbital radius. For a circular target orbit of radius $r_0 > 0$, $\dot\nu \equiv n = \sqrt{\mu / r_0^3} > 0$ is constant and $\ddot\nu \equiv 0$.

## Depends on

- [Inverse-square field (μ/‖r‖³) r, outward for μ > 0](../lipschitz-bounds-for-the-inverse-square-field/inverse-square-field.md)
- [Circular-orbit speed v = √(GM/r)](../kepler-s-third-law-for-circular-orbits/kepler-circular-speed.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)

## Proof depends on

- [Inverse-square field (μ/‖r‖³) r, outward for μ > 0](../lipschitz-bounds-for-the-inverse-square-field/inverse-square-field.md)
- [Algebraic decomposition of the acceleration in a rotating frame](../../rigid-bodies-and-mechanisms/rotating-frames-and-the-coriolis-force/rotating-acceleration-decomposition.md)

## Sources

- K. T. Alfriend, S. R. Vadali, P. Gurfil, J. P. How, and L. S. Breger, *Spacecraft Formation Flying: Dynamics, Control and Navigation*, Butterworth-Heinemann / Elsevier, 2010, [doi:10.1016/C2009-0-17485-8](https://doi.org/10.1016/C2009-0-17485-8), Chapter 5, Section 5.1 (Hill reference frame).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 14.1 (Rotating Hill frame kinematics).
