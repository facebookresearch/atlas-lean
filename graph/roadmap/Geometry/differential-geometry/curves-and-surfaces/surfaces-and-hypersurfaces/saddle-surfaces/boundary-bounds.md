# How the boundary constrains a saddle surface

A compact smooth saddle surface lies in the convex hull of its boundary. If it is a disc containing $p$ and its boundary lies on the sphere of radius $R>0$ about $p$, its boundary length is at least $2\pi R$ and its area is at least $\pi R^2$.

## Expansion

- Establish closed-convex-set containment: a compact smooth saddle surface whose boundary lies in a closed convex set lies in that set. Apply this to the convex hull of the boundary, which is closed by compactness of the boundary and finite-dimensional convex-hull compactness.
- For a compact smooth saddle disc containing $p$ with boundary on the unit sphere about $p$, show that its single boundary loop cannot lie in any open hemisphere. Such a hemisphere would put the convex hull of the loop in an open half-space missing $p$. The [hemisphere lemma](../round-sphere-paths/short-loops.md) then gives boundary length at least $2\pi$.
- For the area estimate, let $\rho(x)=\|x-p\|$. At each regular value $0<r<1$, show that the component of $\{\rho\le r\}$ containing $p$ is a disc. An inner boundary loop would enclose a region in the original disc where $\rho>r$ just beyond the loop. The maximum on that enclosed region would be attained in its interior, where contact from inside a sphere forces positive Gaussian curvature. Applying the scaled perimeter bound to the sublevel disc gives length at least $2\pi r$ on that level alone.
- Use scalar surface coarea on the open subset $U=\{x\in\operatorname{int}S:0<\rho(x)<1\}$ of the disc $S$:

$$
\int_0^1\mathcal H^1(U\cap\rho^{-1}(r))\,dr=\int_U\|\nabla_S\rho\|\,dA.
$$

Here $\mathcal H^1$ is one-dimensional Hausdorff measure, normalized to give ordinary length on a line. The [gradient projection identity](tangential-gradient-projection.md) bounds $\|\nabla_S\rho\|$ by one because the ambient radial gradient has unit norm on $U$. Sard's theorem makes the regular-level estimate valid for almost every $r$. Integrating $2\pi r$ gives area at least $\pi$. Check that the flat unit disc attains both bounds, and use dilation to obtain $2\pi R$ and $\pi R^2$ at radius $R>0$.
- Show that the length bound fails without the disc hypothesis: intersect a sufficiently thin round cylinder with the closed unit ball centered at a point of its waist circle. Verify that the intersection is an annulus bounded by two loops on the sphere and that their combined length tends to zero as the cylinder radius tends to zero.
- Exclude a nonempty, properly embedded, noncompact smooth saddle surface without boundary in a solid circular cone with one nappe and half-angle strictly less than $\pi/2$. A transverse plane perpendicular to the cone axis cuts off a nonempty compact piece on the vertex side with all its boundary in the slicing plane. Convex containment would put the entire piece in that plane, contrary to the presence of points strictly on the vertex side.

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
- [Fitting a short closed path into a hemisphere](../round-sphere-paths/short-loops.md)
- [The surface gradient is the projected ambient gradient](tangential-gradient-projection.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?*, v7](https://arxiv.org/pdf/2012.11814v7), §13B, lemma 13.6, exercise 13.8 and its coarea remark, and exercise 13.9, pp. 111–112; hints p. 199. The boundary length uses the hemisphere lemma 2.23, pp. 25–26. For the meaning of an open surface here, see §8D, pp. 77–78.
- L. Simon, [*Introduction to Geometric Measure Theory*](https://web.stanford.edu/class/math285/ts-gmt.pdf), 2014, ch. 2, §6, formulas 6.3 and 6.6, pp. 66–67 (coarea on a submanifold).
