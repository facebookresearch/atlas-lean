# Return rotation on a spherical parallel

On the outward-oriented round unit sphere, go east once along a parallel of northern geographic latitude $0<\theta<\pi/2$. Use the outward-positive orthonormal frame whose first vector points east along the parallel and whose second points north along the meridian. The change in a continuous lift of the angle of a nonzero parallel tangent vector in this frame is $-2\pi\sin\theta$. Its return angle is $2\pi(1-\sin\theta)$ modulo $2\pi$.

## Depends on

- [Parallel transport along a smooth surface curve](../turning-and-parallel-transport/parallel-transport.md)
- [The tangent space of the sphere is an orthogonal complement](../../../differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/sphere-tangent-space-orthogonal-complement.md)
- [Orienting a smooth surface in three-space](../orientation-of-an-embedded-surface.md)

## Proof depends on

- [Transport in common tangent planes](transport-in-common-tangent-planes.md)
- [Return rotation on a cone](return-rotation-on-a-cone.md)
- [Transport under a Riemannian isometry](transport-under-a-riemannian-isometry.md)

## Expansion

- Write $c(\phi)=(\sin\beta\cos\phi,\sin\beta\sin\phi,\cos\beta)$ in terms of colatitude $0<\beta<\pi$ and increasing longitude $0\le\phi\le2\pi$. For $\beta<\pi/2$ find the meridian tangents' intersection at height $1/\cos\beta$ and compare the tangent planes with those of the cone of half-angle $\pi/2-\beta$. Keep the north cap on the left.
- Recover the angle $2\pi(1-\cos\beta)$ modulo $2\pi$ in both hemispheres, tracking the change of orientation under equatorial reflection. Treat the equator separately and test the sign for reversed traversal.
- Use arbitrarily small northern caps to rule out an isometry from any open spherical neighbourhood onto a planar region. Compare the return maps around the cap boundaries with those in the Euclidean plane and move the pole by a rotation.

## Sources

- F. Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), M2 AAG, 2026–27, PDF dated 10 December 2026, Figure 19 and Exercise E.48(1), p. 260, for the comparison using a tangent cone.
- P. Delplace and A. Venaille, [*From the geometry of Foucault pendulum to the topology of planetary waves*](https://doi.org/10.5802/crphys.28), *Comptes Rendus. Physique* 21 (2020), no. 2, pp. 165–175, p. 168 (clockwise turn through $2\pi\sin\theta$ along a circle of northern latitude $\theta$ and the deflection $2\pi(1-\sin\theta)$) and Figure 1(b), p. 169.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), lecture notes dated 12 January 2011, Theorem 3.4(iii)–(iv), p. 136, for isometry and reparametrization.
