# The two contact velocities

A point marked on a rolling wheel stops for an instant when it meets the track. The place on the track where contact occurs need not stop. The rigid alignment carries the velocity of the contact path on the wheel to the velocity of the contact path on the track exactly when the material point touching at that instant has zero velocity.

## Expansion

- Derive equal contact-path speeds from no sliding, that is $A(t)\dot x(t)=\dot y(t)$ for every $t$, and orthogonality, then integrate to obtain equal lengths on every compact subinterval of the time interval.
- Show that equal speeds do not imply no sliding for the chosen alignment. Take both surfaces to be the same plane, choose perpendicular unit vectors $e_1,e_2$ in it, and set $x(t)=te_1$, $y(t)=te_2$, and $A(t)$ equal to the identity. The speeds agree, but the alignment does not carry one contact velocity to the other.
- Verify the unit-wheel example with center $(0,1)$, rim path $x(t)=(\sin t,1-\cos t)$, and track path $y(t)=(t,0)$. Clockwise rotation by $t$ carries $\dot x(t)$ to $(1,0)$, so the material point at contact is instantaneously at rest even though the track contact path has nonzero velocity.
- Extend the wheel rotation by fixing the third coordinate. Verify that the same construction gives motion without sliding of the unit sphere centered at $(0,1,0)$ along the plane of second coordinate zero, with a great-circle contact path on the sphere and a straight-line contact path in the plane.

## Depends on

- [Regular level sets in local graph coordinates](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [The affine isometry of a contact motion](affine-contact-isometry.md)

## Proof depends on

- [The length of a smooth path from its speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Velocity of the material point at contact](material-contact-velocity.md)

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §3.3.1, Definition 3.18 and Remark 3.19, p. 151; §3.3.2, Definition 3.24 through Remark 3.27, pp. 153–155.
