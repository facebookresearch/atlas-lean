# Theodorsen's unsteady lift on an oscillating airfoil

This node covers Theodorsen's linearized unsteady lift. Consider a flat-plate airfoil of semichord $b > 0$ in incompressible inviscid
flow of speed $U > 0$ and density $\rho$, performing small harmonic plunge $h(t) = \operatorname{Re}(\bar h\,e^{i\omega t})$ and pitch $\alpha(t) = \operatorname{Re}(\bar\alpha\,e^{i\omega t})$,
with complex amplitudes $\bar h, \bar\alpha$, about an axis at $x = ab$ measured from midchord, at reduced frequency $k = \omega b/U > 0$,
with a planar wake and the Kutta condition. Then the lift per unit span is $L(t) = \operatorname{Re}(\bar L\,e^{i\omega t})$ with complex
amplitude

$$\bar L = \pi\rho b^2\big(-\omega^2\bar h + i\omega U\bar\alpha + ab\,\omega^2\bar\alpha\big) + 2\pi\rho U b\,C(k)\Big[i\omega\bar h + U\bar\alpha + i\omega b\big(\tfrac12 - a\big)\bar\alpha\Big],$$

with $h$ positive downward, $\alpha$ positive nose-up (the source's clockwise sense, with the wind to the right), and $L$ positive upward, that is $L = -P$ for the source's vertical force $P$, which is positive downward like $h$; Theodorsen's function is $C(k) = H_1^{(2)}(k)/\big(H_1^{(2)}(k) + i H_0^{(2)}(k)\big)$, where $H_n^{(2)}$ are Hankel
functions of the second kind.

## Expansion

Use the linked motion and force conventions and planar wake convection law to state the full linearized potential problem, including the plate boundary condition, the potential jump across the wake, the far-field condition, and trailing-edge regularity under the Kutta condition. Derive the noncirculatory chord trace from the plate boundary condition, then separate the total lift into the linked noncirculatory load and the circulatory load, deriving the latter from the wake and the Kutta condition. Combine the linked zeroth-order integral with the first-order wake integral, specifying the latter’s limiting interpretation, to obtain the wake-integral quotient and its Hankel form $C(k)$. Pitching moment, typical-section flutter determinants, strip theory, and nonlinear limit cycles are separate topics.

## Depends on

- [Theodorsen’s force and motion sign convention](theodorsen-force-and-motion-signs.md)
- [Strength of a planar wake convected by the stream](convected-planar-wake-strength.md)

## Proof depends on

- [Noncirculatory lift from the pitch–plunge chord potential](noncirculatory-pitch-plunge-lift.md)
- [Zeroth-order wake integral in Bessel form](zeroth-order-theodorsen-wake-integral.md)

## Sources

- T. Theodorsen, General theory of aerodynamic instability and the mechanism of flutter, NACA Report 496, 1935, [NASA Technical Reports Server](https://ntrs.nasa.gov/citations/19930090935): the sign conventions for $h$, the angles and the wind direction on pp. 4–5, $C(k)$ in Hankel functions in the footnote on p. 8, and the total force $P$ and the vertical-force equation of motion, in which $P$ acts in the sense of $h$, on p. 9.
- T. H. G. Megson, *Aircraft Structures for Engineering Students*, 5th edition, Butterworth-Heinemann, 2012, for elementary aeroelasticity.
