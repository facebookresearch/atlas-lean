# How the boundary constrains a saddle surface

A compact smooth saddle surface lies in the convex hull of its boundary. If it is a disc containing $p$ and its boundary lies on the sphere of radius $R>0$ about $p$, its boundary length is at least $2\pi R$ and its area is at least $\pi R^2$.

## Expansion

- If the boundary of a compact smooth saddle surface lies in a closed convex set in three-space, the whole surface lies there. In particular it lies in the convex hull of its boundary: that hull is closed because the boundary is compact.
- Let a compact smooth saddle disc contain $p$ and have its boundary on the Euclidean sphere of radius one centred at $p$. Its single boundary loop cannot fit into an open hemisphere about $p$, since then its convex hull would miss $p$. The hemisphere lemma for closed spherical curves gives boundary length at least $2\pi$.
- Under the same hypotheses the disc has area at least $\pi$. The flat unit disc attains both bounds.
- The length bound is false without the disc hypothesis. Intersect a thin round cylinder with the closed unit ball centred at a point on its waist circle. For sufficiently small cylinder radius this cuts out an annulus with two boundary loops on the sphere, whose total length tends to zero with the cylinder radius.
- A nonempty properly embedded, noncompact smooth saddle surface without boundary cannot lie in a solid circular cone with one nappe and half-angle strictly less than $\pi/2$. A transverse plane across the cone would cut off a compact piece on the vertex side with all its boundary in that plane.

For the area bound, cut at a regular value $0<r<1$ of distance from $p$. The sublevel component containing $p$ is a disc: an inner boundary loop would enclose a hole in the original disc, with distance greater than $r$ just inside the hole. At an interior maximum there the sheet would touch a containing sphere from within, forcing positive Gaussian curvature. The length bound scaled to radius $r$ now gives at least $2\pi r$ on this level alone. Integrating these lengths uses surface coarea, not just regularity of the cuts. For $\rho(x)=|x-p|$ and $U=\{0<\rho<1\}$ in the disc interior, the scalar coarea formula gives $\int_0^1 \mathcal H^1(U\cap\rho^{-1}(r))\,dr=\int_U |\nabla_S\rho|\,dA$. Here $\nabla_S\rho$ is the tangential projection of the ambient unit radial vector, so the right side is at most the area of the disc. The lower bound on almost every level therefore gives area at least $\int_0^1 2\pi r\,dr=\pi$. Dilation gives the bounds for radius $R$.

## Depends on

- [The smooth saddle condition](asymptotic-directions.md)
- [Compactness of a finite-dimensional convex hull](../../../../convex-geometry/exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)
- [Length of a smooth Euclidean arc](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Riemannian volume, in dimension two](../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- The spherical length estimate used here is PZ lemma 2.23: a closed curve on the unit sphere of length less than $2\pi$ fits in an open hemisphere. Dilation gives the threshold $2\pi r$ on a sphere of radius $r$.
- Surface coarea for a smooth real function on an embedded surface equates its integrated level lengths with the integral of its tangential gradient norm (Simon, ch. 2, §6). It applies on the open set $U$ above, which excludes the centre and the boundary.
- [Regular heights and exceptional plane slices](../smooth-embedded-surface-patches/slicing-by-planes.md)
- [Regular values of the radial function away from its centre](../../../differentiable-manifolds/differential-topology/sard-s-theorem/sard-euclidean-open.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, lemma 13.6, exercise 13.8 and its coarea remark, and exercise 13.9, pp. 111–112; hints p. 199. The boundary length uses the hemisphere lemma 2.23, pp. 25–26. For the meaning of an open surface here, see §8D, pp. 77–78.
- L. Simon, [*Introduction to Geometric Measure Theory*](https://web.stanford.edu/class/math285/ts-gmt.pdf), 2014, ch. 2, §6, formulas 6.3 and 6.6, pp. 66–67 (coarea on a submanifold).
