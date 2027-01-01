# The affine isometry of a contact motion

For a [contact motion](contact-motion.md) $A$ along the tracks $x$ and $y$ on $I$, the associated affine isometry at time $t\in I$ is the map $g_t:\mathbb R^n\to\mathbb R^n$ given by

$$
g_t(z)=y(t)+A(t)(z-x(t)).
$$

An affine isometry with linear part $A(t)$ is a map of the form $z\mapsto A(t)z+b$ with $b\in\mathbb R^n$. The requirement $g_t(x(t))=y(t)$ fixes $b=y(t)-A(t)x(t)$, so $g_t$ is the unique such isometry carrying $x(t)$ to $y(t)$. The condition on the linear tangent spaces alone does not constrain $b$.

## Depends on

- [Contact motion of one embedded submanifold on another](contact-motion.md)

## Proof depends on

None.

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), ETH Zürich lecture notes, 12 January 2011 version, §3.3.1, Remark 3.19, equation (3.18), p. 151.
