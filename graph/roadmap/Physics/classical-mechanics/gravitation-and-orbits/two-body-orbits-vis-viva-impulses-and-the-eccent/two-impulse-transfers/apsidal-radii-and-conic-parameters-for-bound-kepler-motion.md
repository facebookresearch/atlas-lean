# Apsidal radii and conic parameters for bound Kepler motion

Let $\mu>0$. Consider a complete planar Kepler motion: a twice differentiable position $X(t)$ in a plane through the origin, defined for every real time, with $r=|X|>0$, velocity $V=\dot X$ and acceleration $\dot V=-\mu X/r^3$. Regard the plane as a subspace of three-dimensional Euclidean space. At one time suppose the specific energy $E=|V|^2/2-\mu/r$ is negative and the specific angular momentum $H=X\times V$ is nonzero. This excludes radial collision orbits.

Set $a=-\mu/(2E)$ and let $e$ be the length of the eccentricity vector $(V\times H)/\mu-X/r$ at that time. Then $a>0$, $0\le e<1$, and the motion traces the whole ellipse of semimajor axis $a$ and eccentricity $e$ with the origin at a focus. In suitable orthonormal coordinates $(x,y)$ in the plane its image is exactly

$$
\frac{(x+ae)^2}{a^2}+\frac{y^2}{a^2(1-e^2)}=1.
$$

If $e=0$, the radius is constant at $a$ and there are no distinct apses. Otherwise the minimum radius $p$ (periapsis) and maximum radius $q$ (apoapsis) satisfy $0<p<q$ and

$$
a=\frac{p+q}{2},\qquad e=\frac{q-p}{p+q},\qquad E=-\frac{\mu}{p+q}.
$$

Conversely, for this $\mu$, every pair $0<p<q$ is realized by such a complete noncircular motion.

## Depends on

- [Planar Kepler arc](../is-planar-kepler-arc.md): the equations hold on every finite time interval.
- [Spatial representation of a planar state](../spatial-state.md)
- [Specific energy](../specific-energy.md) and [energy-defined semimajor axis](../semi-major-axis.md)
- [Eccentricity vector](../eccentricity-vector.md) and [its length](../eccentricity.md)

## Proof depends on

- [Energy and angular momentum of a planar Kepler arc](energy-and-angular-momentum-of-a-planar-kepler-arc.md)
- [Angular momentum in the orbit plane](../cross-spatial-state.md)
- [Eccentricity–energy identity](../eccentricity-sq.md) and [bounds for a negative-energy nonradial state](../eccentricity-lt-one-and-semi-major-axis.md)
- [Principal argument](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md) and [unit-circle coordinates](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): the initial eccentric anomaly.
- [Kepler's equation](../../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/kepler-s-equation/kepler-s-equation-has-a-unique-solution.md): the scalar equation for eccentric anomaly, including existence and differentiability of its solution.
- [Chain rule](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), [mean value theorem](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and [intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

Separate the characterization of the complete orbit, including the circular case, from the realization of a prescribed pair of distinct apsidal radii.

## Sources

The result is derived here. The following locators are for the orbital conventions and parametrizations.

- M. Avendaño, V. Martín-Molina, J. Martín-Morales and J. Ortigas-Galindo, [*An algebraic approach to the minimum-cost multi-impulse orbit transfer problem*](https://arxiv.org/pdf/1508.02243v1#page=2), arXiv:1508.02243v1, published in *J. Guidance, Control, and Dynamics* 39 (2016), 1734–1743, nonradial conics and traversal of the ellipse, §2, pp. 2–3, (1)–(5) (not read; unverified).
- J. Peraire and S. Widnall, [*Central Force Motion: Orbits*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/0bb19205a6316ba88f88284bf7257ec6_MIT16_07F09_Lec16.pdf), MIT 16.07, Lecture L16, Fall 2008, version 1.1, polar equation, energy classification and elliptic energy, pp. 1–2, (1)–(8) (not read; unverified).
- S. Widnall and J. Peraire, [*Orbit Transfers and Interplanetary Trajectories*](https://ocw.mit.edu/courses/16-07-dynamics-fall-2009/e6393974ce4ed22b095f2e1d1a6a8e81_MIT16_07F09_Lec17.pdf#page=2), MIT 16.07, Lecture L17, Fall 2008, version 2.0, prescribed apses and semimajor axis of the transfer ellipse, pp. 2–3, (1)–(2) (not read; unverified).
