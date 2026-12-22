# Speeds and energy at the apses of a Kepler ellipse

Let $\mu>0$. In the attractive Kepler problem a complete orbit with negative specific energy $E$ and nonzero specific angular momentum is an ellipse, with the attracting centre at a focus. For a noncircular ellipse write $p$ and $q$ for the minimum and maximum radii, respectively. Its semimajor axis $a$, eccentricity $e$ and energy satisfy

$$
a=\frac{p+q}{2},\qquad e=\frac{q-p}{p+q},\qquad E=-\frac{\mu}{p+q}.
$$

At both apses the velocity is tangent to the circle about the focus at that radius. The respective speeds are

$$
v_p=\sqrt{\frac{2\mu q}{p(p+q)}},\qquad
v_q=\sqrt{\frac{2\mu p}{q(p+q)}}.
$$

Conversely, any $0<p<q$ occur as the two apsidal radii of such an ellipse. The arc from periapsis to the next apoapsis takes half a period.

## Depends on

- [Premises of a planar Kepler arc on a time interval](../is-planar-kepler-arc.md): the equations hold on every finite segment of the complete orbit.
- [Specific energy of a relative two-body state](../specific-energy.md)
- [Energy-defined semi-major axis a = −μ / (2 E)](../semi-major-axis.md)
- [Eccentricity, the length of the eccentricity vector](../eccentricity.md)

## Proof depends on

- [Energy and angular momentum of a planar Kepler arc](energy-and-angular-momentum-of-a-planar-kepler-arc.md)
- [For μ > 0, E < 0 and h ≠ 0, the eccentricity is below 1 and a > 0](../eccentricity-lt-one-and-semi-major-axis.md)
- [Kepler's equation has a unique solution and gives the time on an elliptic orbit](../../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/kepler-s-equation/kepler-s-equation-has-a-unique-solution.md): for the elliptic parametrization and the time between opposite apses.
- [Vis-viva equation for a state of negative energy](../vis-viva.md): to evaluate the two speeds.

## Expansion

Establish the conic equation from conservation of the eccentricity vector for nonradial motion. In the elliptic case identify the two extrema of the radius, construct the orbit with the prescribed apses and check the time law between them. Treat the circle separately when identifying extrema.

## Sources

- M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo, [*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*](https://arxiv.org/pdf/1508.02243v1#page=2), arXiv:1508.02243v1, published in *J. Guidance, Control, and Dynamics* 39 (2016), 1734–1743, §2, pp. 2–3, (1)–(5), for the nonradial conic and passage through its points in the elliptic case.
- J. Peraire and S. Widnall, [*Central Force Motion: Orbits*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/0bb19205a6316ba88f88284bf7257ec6_MIT16_07F09_Lec16.pdf), MIT 16.07, Lecture L16, Fall 2008, version 1.1, pp. 1–2, (1)–(8), for the polar equation, time law, energy classification and elliptic energy.
- S. Widnall and J. Peraire, [*Orbit Transfers and Interplanetary Trajectories*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/e6393974ce4ed22b095f2e1d1a6a8e81_MIT16_07F09_Lec17.pdf#page=2), MIT 16.07, Lecture L17, Fall 2008, version 2.0, pp. 2–3, the transfer ellipse and (1)–(2), for the prescribed apses, semimajor axis and endpoint speeds.
