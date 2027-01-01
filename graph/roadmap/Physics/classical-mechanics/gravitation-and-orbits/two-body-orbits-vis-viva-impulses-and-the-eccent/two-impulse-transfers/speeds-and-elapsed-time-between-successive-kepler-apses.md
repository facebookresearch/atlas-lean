# Speeds and elapsed time between successive Kepler apses

Let $\mu>0$ and let $X(t)$ be a complete, noncircular planar Kepler motion about the origin. Thus $X$ is twice differentiable for all real $t$, $r=|X|>0$, $V=\dot X$ and $\dot V=-\mu X/r^3$. Assume negative specific energy $|V|^2/2-\mu/r<0$ and nonzero specific angular momentum $X\times V$, with the plane embedded in three dimensions. Write $p<q$ for the minimum and maximum of $r$. Neither radial collision orbits nor circles, which have no distinct apses, are included.

At every periapsis ($r=p$) and apoapsis ($r=q$), the velocity is tangent to the circle of that radius centered at the origin: $X\cdot V=0$. The respective speeds are

$$
v_p=\sqrt{\frac{2\mu q}{p(p+q)}},\qquad
v_q=\sqrt{\frac{2\mu p}{q(p+q)}}.
$$

The position has a least positive period $T$. For every periapsis time $t_p$, the first apoapsis strictly after $t_p$ occurs at $t_p+T/2$.

## Depends on

- [Planar Kepler arc](../is-planar-kepler-arc.md): the equations hold on every finite time interval.
- [Specific energy](../specific-energy.md) and [speed](../speed-sq.md)
- [Spatial representation of a planar state](../spatial-state.md)
- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Functions with a period](../../../../../Algebra/algebraic-identities/functions-with-a-period/statement.md)

## Proof depends on

- [Apsidal radii and conic parameters for bound Kepler motion](apsidal-radii-and-conic-parameters-for-bound-kepler-motion.md)
- [Vis-viva equation for a state of negative energy](../vis-viva.md)
- [Fermat's theorem at an extremum](../../../../../Analysis/calculus-in-normed-spaces/fermat-rule/is-local-extr-has-fderiv-at-eq-zero.md)
- [Kepler's equation and the elliptic time law](../../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/kepler-s-equation/kepler-s-equation-has-a-unique-solution.md)
- [Equality of unit-circle exponentials](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)

## Expansion

Distinguish the instantaneous velocity at either extremum from the elapsed time to the next opposite extremum. The period is the least period of the position, not just a return time of the radius.

## Sources

The result is derived here. The following locators are for the time and velocity conventions.

- J. Peraire and S. Widnall, [*Central Force Motion: Orbits*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/0bb19205a6316ba88f88284bf7257ec6_MIT16_07F09_Lec16.pdf), MIT 16.07, Lecture L16, Fall 2008, version 1.1, polar equation and time law, pp. 1–2, (1)–(8) (not read; unverified).
- S. Widnall and J. Peraire, [*Orbit Transfers and Interplanetary Trajectories*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/e6393974ce4ed22b095f2e1d1a6a8e81_MIT16_07F09_Lec17.pdf#page=2), MIT 16.07, Lecture L17, Fall 2008, version 2.0, transfer ellipse and endpoint speeds, pp. 2–3, (1)–(2) (not read; unverified).
