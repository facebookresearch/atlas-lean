# Velocity of the material point at contact

Let $A$ be a [contact motion](contact-motion.md) along the tracks $x$ and $y$ on $I$ and let $g_t$ be its associated affine isometry. For every $s\in I$, hold the material point $x(s)$ fixed in the source and differentiate only with respect to the motion parameter $t$. Its ambient velocity at time $s$ is

$$
\left.\frac{d}{dt}g_t(x(s))\right|_{t=s}=\dot y(s)-A(s)\dot x(s).
$$

The dots denote time derivatives of the contact curves; at an included endpoint the derivative is taken from within $I$.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)
- [The affine isometry of a contact motion](affine-contact-isometry.md)

## Proof depends on

None.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), ETH Zürich lecture notes, 12 January 2011 version, §3.3.2, fixed-point velocity calculation following Definition 3.24, p. 154.
