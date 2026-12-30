# Image of a circle under inversion

Let $c$ be a point of the Euclidean plane and $R > 0$, and let $\iota(x) = c + \dfrac{R^2}{|x - c|^2}(x - c)$ for $x \ne c$ be the inversion with center $c$ and radius $R$ ([`EuclideanGeometry.inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L45 "EuclideanGeometry.inversion")). Let $\omega$ be the circle with center $y$ and radius $\rho > 0$, and suppose that $c \notin \omega$, that is, $d = |y - c| \ne \rho$. Then $\iota$ maps $\omega$ bijectively onto the circle with center

$$c + \frac{R^2}{d^2 - \rho^2}\,(y - c)$$

and radius

$$\frac{R^2 \rho}{|d^2 - \rho^2|},$$

which again does not pass through $c$.

If $y = c$ the image is the circle with center $c$ and radius $R^2/\rho$. If $y \ne c$, the center of the image circle lies on the ray from $c$ through $y$ when $c$ is outside $\omega$ and on the opposite ray when $c$ is inside, and it is not the image of $y$.

For the other configurations, see the images of [a circle through $c$](../inversion-of-spheres-and-hyperplanes/image-of-a-sphere-through-the-centre.md), [a line not through $c$](../inversion-of-spheres-and-hyperplanes/image-of-a-perpendicular-bisector.md) and [a line through $c$](../inversion-of-spheres-and-hyperplanes/affine-subspaces-through-the-centre.md).

## Sources

- ATLAS, `MathlibExt.Geometry.Euclidean.bijOn_inversion_sphere_of_dist_ne`. The circle result is the plane case of this theorem for spheres in affine spaces modeled on real inner product spaces.
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, Theorem 10.1.2 (not read; unverified).
- R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the Circle*, Houghton Mifflin, 1929, §71, pp. 49–51 (not read; unverified).
- *Inversive geometry*, Wikipedia, sections "Properties" and "Transforming circles into circles" (not read; unverified).
