# Hyperbolic metric and area on the upper half-plane

- [Region Above](region-above.md)
- [Semicircle Height](semicircle-height.md)
- [Ideal Polygon](ideal-polygon.md)
- [Area above a graph](volume-region-above.md)
- [Ideal triangles with a vertex at `∞` have area `π`](volume-region-above-semicircle-height.md)
- [Triangles with a vertex at `∞`](volume-region-above-semicircle-height-co.md)
- [The angles of a triangle with a vertex at `∞`](angle-i-tangent-semicircle.md)
- [Ideal polygons](volume-ideal-polygon.md)
- [Triangles with a vertical side to the right of the opposite vertex](volume-triangle-of-vertical-side.md)

## Two cylinders: does the shortest loop exist?

Equip the upper half-plane with $ds^2=(dx^2+dy^2)/y^2$, of curvature $-1$. The translation $T(z)=z+1$ is parabolic and the dilation $H(z)=e^\ell z$, $\ell>0$, is hyperbolic, with axis the imaginary axis and minimum displacement $\ell$. Each generates an infinite cyclic group acting freely, and both quotients are diffeomorphic to an annulus $S^1\times\mathbb R$: the first is a cusp, the second an infinite tube. A closed curve going once around corresponds to the generator, and lifts to an arc joining a point to its image. The two quotients differ in whether such a loop has a shortest representative.

- **The cusp of $T$.** The circle at height $y$ has length $1/y$, so loops going once around can be arbitrarily short, and no closed geodesic represents them, the generator being parabolic. The truncated cusp above height $Y>0$ has finite area, equal to the length $1/Y$ of its boundary circle, but the whole cusp has infinite area.
- **The tube of $H$.** The imaginary axis projects to a closed geodesic of length $\ell$, the minimum displacement of $H$. It is the unique closed geodesic going once around, and the shortest closed curve in its homotopy class: such a curve lifts to an arc from a point $x$ to $H(x)$, and these are at distance at least $\ell$. This is the [attained displacement of an axial isometry](../../cat-0-spaces/displacement-and-axes-of-an-isometry.md), read as a loop length.

The modular group gives a different contrast. At the images of the elliptic points $i$ and $\rho=e^{2\pi i/3}$, of orders two and three, the quotient Riemann surface takes as coordinate the square, respectively the cube, of a disk coordinate centred at the elliptic point: there the quotient map reads $w\mapsto w^m$ with $m=2,3$. The [modular fundamental domain](../../../../NumberTheory/not-yet-classified/fundamental-domain-exact-volume/volume-fd-eq.md) has area $\pi/3$.

## Expansion

Derived here, not stated by the cited sources:

- For $T$, glue the two sides of $0\le x\le1$. The area above height $Y>0$ is $\int_Y^\infty dy/y^2=1/Y$, so it is the other end, $y\downarrow0$, that makes the area of the cylinder infinite. No loop going once around has length zero.
- For $H$, write $z=e^{u+i\theta}$ with $0<\theta<\pi$. Now $u$ is periodic, with period $\ell$, and the metric is $(du^2+d\theta^2)/\sin^2\theta$. Both ends have infinite area, since the area of an angular band is $\ell\int d\theta/\sin^2\theta$. A circle at fixed angle has length $\ell/\sin\theta$. No path going once around does better than $\ell$: its length is at least $\int|du|\ge\ell$, and equality forces $\theta=\pi/2$ along the traversal.
- At the order-two and order-three points the side identifications of the fundamental domain give a hyperbolic orbifold, not a surface quotient that is a local isometry: the disk downstairs is a smooth Riemann surface in the coordinate $w^m$, but the projection from the upper half-plane is not a local isometry at its centre.

## Sources

- Sheet 7 of the Orsay course *Groups and geometry*, M2 AAG 2026–2027, [Exercise 3](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/td7-26.pdf), poses the comparison of the three quotients.
- B. Martelli, [*An Introduction to Geometric Topology*, arXiv:1610.02592v3](https://arxiv.org/pdf/1610.02592v3#page=71), Proposition 2.2.8(3) and Corollary 2.2.9, pp. 63–64 (hyperbolic transformations, their axis and minimum displacement); [§§4.1.2–4.1.5](https://arxiv.org/pdf/1610.02592v3#page=118), pp. 110–114: infinite tubes and their core geodesic, Proposition 4.1.5; cusps, Proposition 4.1.7 and Example 4.1.8; Proposition 4.1.13 and Corollary 4.1.15 (closed geodesics represent the hyperbolic classes and are shortest in their homotopy class).
- J. S. Milne, [*Modular Functions and Modular Forms*, version 1.31](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=35), §2, Example 2.19 and pp. 35–36 (the complex structure of the quotient at the elliptic points).
