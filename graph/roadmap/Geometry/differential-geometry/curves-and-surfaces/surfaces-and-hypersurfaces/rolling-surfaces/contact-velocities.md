# The two contact velocities

A point marked on a rolling wheel stops for an instant when it meets the track. The place on the track where contact occurs need not stop. The rigid alignment carries the velocity of the contact path on the wheel to the velocity of the contact path on the track exactly when the material point touching at that instant has zero velocity.

## Expansion

- Let $M,S$ be smooth embedded surfaces in $\mathbb R^n$, and $x:I\to M$, $y:I\to S$ smooth paths on the same interval. A contact motion has a smooth orthogonal linear part $A(t)$ taking $T_{x(t)}M$ onto $T_{y(t)}S$. It takes their orthogonal complements onto one another as well. This is first-order contact; it does not require the surfaces to lie on opposite sides of a support plane.
- The unique affine isometry with linear part $A(t)$ carrying $x(t)$ to $y(t)$ is $g_t(z)=y(t)+A(t)(z-x(t))$. Thus the assigned linear alignment and the contact pair fix the translation; matching tangent planes by itself does not fix it.
- No sliding means $A(t)\dot x(t)=\dot y(t)$ at every time. For a fixed instant $s$, the velocity of the material point $x(s)$ is $\left.\frac{d}{dt}g_t(x(s))\right|_{t=s}=\dot y(s)-A(s)\dot x(s)$. Its vanishing for every $s$ is exactly no sliding, not the condition $\dot y=0$.
- No sliding implies equal speeds and hence equal lengths on every compact subinterval. The converse fails even for two copies of a plane: take $x(t)=t e_1$, $y(t)=t e_2$ for perpendicular unit directions and $A(t)=1$. The speeds agree, but the contact velocities do not match under this motion.
- For the unit wheel with centre $(0,1)$, put $x(t)=(\sin t,1-\cos t)$ on its rim and $y(t)=(t,0)$ on the track. Clockwise planar rotation by $t$ takes $\dot x(t)$ to $(1,0)$, so the contact point has zero material velocity. Extending the rotation by the identity in the third coordinate rolls the unit sphere centred at $(0,1,0)$ along the plane of second coordinate zero: the contacts trace a great circle on the sphere and a line on the plane.

## Depends on

- [Regular level sets in local graph coordinates](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)

## Proof depends on

- [The length of a smooth path from its speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §3.3.1, Definition 3.18 and Remark 3.19, p. 151; §3.3.2, Definition 3.24 through Remark 3.27, pp. 153–155.
