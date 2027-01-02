# Two measures of a shadow give the same projection body

Let $n\ge 2$ be an integer and $K\subset\mathbb R^n$ a compact convex set with nonempty interior.
For each unit vector $u$, let $p_u:\mathbb R^n\to u^\perp$ be orthogonal projection and
$i_u:u^\perp\to\mathbb R^n$ the inclusion. Write $\lambda_{u^\perp}$ for Lebesgue measure in
orthonormal coordinates on $u^\perp$, and $\mathcal H_E^{n-1}$ for ambient Hausdorff measure
normalised to agree with Lebesgue measure on Euclidean $\mathbb R^{n-1}$.

The brightness $b_K(u)$ satisfies

$$
b_K(u):=\lambda_{u^\perp}(p_u(K))
=\mathcal H_E^{n-1}\bigl(i_u(p_u(K))\bigr).
$$

Either choice of measure gives the same convex body

$$
\Pi K=\{x\in\mathbb R^n:\langle u,x\rangle\le b_K(u)\text{ for every unit }u\}.
$$

## Depends on

- [Convex bodies in Euclidean space](../../../../discrete-geometry/packings-and-coverings/coverings-of-bodies-and-spaces/hadwiger-covering-and-illumination-problem/is-convex-body.md)
- [Euclidean normalisation of Hausdorff measure](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md)
- Orthogonal projection onto a linear hyperplane and its inclusion in the ambient space.

## Proof depends on

- [The measure of a shadow in its hyperplane is its ambient Hausdorff measure](hyperplane-measure-of-a-shadow-is-its-ambient-hausdorff-measure.md), for the equality of the two measures
- [The projection body of a convex body is a convex body](the-projection-body-is-a-convex-body.md), for the convex-body property of $\Pi K$
- [Hausdorff measure of an isometric image](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md)
- [Volume in orthonormal coordinates](../../../../euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md)
- Closedness and convexity of intersections of closed half-spaces.

## Expansion

The equality of the two measures of brightness and the convex-body property of $\Pi K$ have pages, listed above. No further steps need pages.

## Sources

The result is derived here.
