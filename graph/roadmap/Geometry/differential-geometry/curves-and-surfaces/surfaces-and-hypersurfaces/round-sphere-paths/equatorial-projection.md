# Equatorial projections and counting visits

Two experiments recover the length of a rectifiable traversal $x:[a,b]\to S^2$. In one, retain only longitude relative to a random axis and follow the resulting path around its equator. In the other, fix a random equator and count how many parameter values visit it. The first experiment measures length; the second counts visits, not distinct points of the trace. In both, the pole $u$ has law $dA/(4\pi)$ on the unit sphere.

## Expansion

- Show that the trace of a continuous rectifiable spherical path has spherical area zero, using its Lipschitz arclength parametrization. Its antipodal image also has area zero, so almost every pole avoids both sets. For each such pole, show that the projected traversal is defined throughout and remains rectifiable.
- Derive the projected speed $\lvert u\cdot(y\times v)\rvert/(1-(u\cdot y)^2)$ for tangent velocity $v$ at $y$ and $u\ne\pm y$. Show that its mean under $dA/(4\pi)$ is $\|v\|$: for $v\ne0$, measure the polar angle $\theta$ from $y$ and the azimuth $\phi$ from $v$, so that the speed is $\|v\|\lvert\sin\phi\rvert/\sin\theta$. Use the [spherical area density](spherical-area-density.md) to cancel the denominator and evaluate the mean. For $v=0$, the projected speed is zero.
- Establish $L(x)=\mathbb E_u L(P_u\circ x)$ for continuous rectifiable spherical paths. Apply the speed formula almost everywhere in arclength and interchange the nonnegative integrals over arclength and pole, without assuming a uniform derivative bound near the poles.
- Recover [open-hemisphere containment](short-loops.md) by projection. For a closed path of length less than $2\pi$, choose a nonsingular pole whose projected loop also has length less than $2\pi$. Show that this loop misses a point of its equator. Cut there to obtain an angular coordinate: a closed traversal must go from its least to its greatest angle and back, so its length is at least twice the angular span. The span is thus less than $\pi$, and the unit vector at its midpoint has positive dot product with every projected point and therefore with every point of the original path.
- For $x:[a,b]\to S^2$, prove the rectifiable crossing formula $L(x)=\pi\mathbb E_u N(u)$, where $N(u)=\#\{t\in(a,b):u\cdot x(t)=0\}$ may be infinite and counts parameter values rather than distinct points. Show that omitting endpoint contacts does not change the mean and that $N(u)$ is finite almost surely. In particular, a great circle traversed twice has four visits for almost every pole, although its trace meets the equator at only two points; its traversal length is $4\pi$, not $2\pi$.

## Depends on


- [Length seen from a random direction](../../plane-and-space-curves/length-by-projection/directional-variation.md)
- [Following a great circle past its shortest arc](great-circle-motion.md)
- [Projection onto a pole's equator](equatorial-projection-map.md)

## Proof depends on

- [Area density in spherical coordinates](spherical-area-density.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2H, Advanced Exercises 2.27(a,b) and the great-circle intersection formula immediately following, pp. 26–27; projection argument, p. 188.
- Theodore Shifrin, [*Differential Geometry: A First Course in Curves and Surfaces*](https://math.franklin.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf), April 2021, ch. 1, §3, Proposition 3.2, p. 25, and Exercise 12, pp. 33–34 (the piecewise $C^1$ crossing formula; the parametrisation in the exercise counts visits).
