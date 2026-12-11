# Equatorial projections and counting visits

Two experiments recover the length of a rectifiable traversal $x:[a,b]\to S^2$. In one, retain only longitude relative to a random axis and follow the resulting path around its equator. In the other, fix a random equator and count how many parameter values visit it. The first experiment measures length; the second counts visits, not distinct points of the trace. In both, the pole $u$ has law $dA/(4\pi)$ on the unit sphere.

## Expansion

- For $y\ne\pm u$ on $S^2$ the equatorial projection is $P_u(y)=(y-(u\cdot y)u)/\sqrt{1-(u\cdot y)^2}$. A rectifiable path has trace of spherical area zero (it is the image of its Lipschitz arclength path); so almost every pole avoids both the trace and its negative. For each such pole the projected traversal is defined throughout and is rectifiable.
- For a tangent velocity $v$ at $y$ and $u\ne\pm y$, the projected speed is $|u\cdot(y\times v)|/(1-(u\cdot y)^2)$. Its normalised mean over $u$ is $\|v\|$: with polar angle $\theta$ measured from $y$ and azimuth $\phi$ from $v\ne0$, the speed is $\|v\|\,|\sin\phi|/\sin\theta$, whose denominator cancels the area factor.
- For any continuous rectifiable spherical path, $L(x)=\mathbb E_u L(P_u\circ x)$. On an arclength parametrisation the speed formula applies almost everywhere; nonnegative integration interchanges the parameter and pole averages. No uniform derivative bound near a pole is needed.
- If $x$ is closed and $L(x)<2\pi$, some nonsingular pole gives a closed projection of length less than $2\pi$. This projection cannot cover its equator; after cutting the equator at a missed point, going from the least to the greatest angle and back costs at least twice their separation. Its angular span is therefore less than $\pi$. The unit vector towards the midpoint of that span has strictly positive dot product with every projected point, hence also with every original point. This gives a projection proof of [open-hemisphere containment](short-loops.md).
- Put $N(u)=\#\{t\in(a,b):u\cdot x(t)=0\}$, allowing infinity. Dropping contacts at the endpoints changes no mean. The spherical crossing formula is $L(x)=\pi\mathbb E_u N(u)$; in particular the count is finite almost surely. On a great circle traced twice, almost every equator meets the image in two points but the traversal visits it four times, giving $4\pi$ rather than $2\pi$.

## Depends on

- [Length seen from a random direction](../../plane-and-space-curves/length-by-projection/directional-variation.md)
- [Following a great circle past its shortest arc](great-circle-motion.md)

## Sources

- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §2H, Advanced Exercises 2.27(a,b) and the great-circle intersection formula immediately following, pp. 26–27; projection argument, p. 188.
- Theodore Shifrin, [*Differential Geometry: A First Course in Curves and Surfaces*](https://math.franklin.uga.edu/sites/default/files/inline-files/ShifrinDiffGeo.pdf), April 2021, ch. 1, §3, Proposition 3.2, p. 25, and Exercise 12, pp. 33–34 (the piecewise $C^1$ crossing formula; the parametrisation in the exercise counts visits).
