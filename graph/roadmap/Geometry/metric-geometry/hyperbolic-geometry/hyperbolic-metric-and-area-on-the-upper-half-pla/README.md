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

In the upper half-plane with $ds^2=(dx^2+dy^2)/y^2$ (curvature $-1$), identify points by the iterates of one isometry. Translation $T(z)=z+1$ and dilation $H(z)=e^\ell z$, $\ell>0$, both give smooth cylinders of infinite area. But a loop going once around one cylinder can be arbitrarily short; on the other there is a shortest such loop. To see the difference, lift a loop of winding number one: it joins a point to its translate, with the same length as downstairs.

For $T$, glue the two sides of $0\le x\le1$. The circle at height $y$ has length $1/y$, so these loops approach length zero as they run out the cusp. No winding-one loop has length zero. The area above height $Y>0$ is $\int_Y^\infty dy/y^2=1/Y$: a cusp neighbourhood has finite area, **not** the whole cylinder. It is the other end, $y\downarrow0$, that makes the area infinite.

For $H$, write $z=e^{u+i\theta}$ with $0<\theta<\pi$. Now it is $u$ that is periodic, with period $\ell$, and the metric is $(du^2+d\theta^2)/\sin^2\theta$. Both ends have infinite area, since the area of an angular band is $\ell\int d\theta/\sin^2\theta$. A circle at fixed angle has length $\ell/\sin\theta$. No other winding-one path can do better than $\ell$: its length is at least $\int |du|\ge\ell$. Equality forces $\theta=\pi/2$ along the traversal. The imaginary axis therefore projects to the closed geodesic of length $\ell$ at the centre of the cylinder. This is the [attained displacement of an axial isometry](../../cat-0-spaces/displacement-and-axes-of-an-isometry.md), interpreted as a loop length.

The [modular fundamental domain](../../../../NumberTheory/not-yet-classified/fundamental-domain-exact-volume/volume-fd-eq.md) illustrates a different distinction: it has area $\pi/3$, but its side identifications give a hyperbolic orbifold, not a local-isometric surface quotient at the order-two and order-three points. In a disk coordinate the quotient there is $w\mapsto w^m$ ($m=2,3$). The disk downstairs is a smooth Riemann surface in this coordinate, but the projection from upstairs is not a local isometry at its centre.

[Orsay, *Groups and geometry*, Sheet 7, exercise 3](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/td7-26.pdf) poses the comparison. For the tube and cusp models and the loop-lifting argument see B. Martelli, [*An Introduction to Geometric Topology*](https://arxiv.org/pdf/1610.02592v3#page=118), §§4.1.2–4.1.5, especially Example 4.1.8 and Proposition 4.1.13. For the two elliptic charts see J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf#page=36), §2, p. 36.
