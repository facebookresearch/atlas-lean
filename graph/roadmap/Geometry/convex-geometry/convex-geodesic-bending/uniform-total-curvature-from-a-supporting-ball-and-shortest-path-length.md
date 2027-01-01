# Uniform total curvature from an inner ball and shortest-path length

Let $K\subseteq\mathbb R^3$ be a convex body with smooth boundary. For some $\varepsilon>0$ suppose

$$
B(0,\varepsilon)\subseteq K\subseteq B(0,1),
$$

where $B(0,r)=\{x\in\mathbb R^3:\|x\| < r\}$ is the open Euclidean ball. Let $d_{\partial K}$ be the induced length distance on the boundary, measured using Euclidean lengths of paths in $\partial K$. Suppose $\ell>0$ and $c:[0,\ell]\to\partial K$ is a unit-speed shortest path on the whole interval, meaning that

$$
d_{\partial K}(c(s),c(t))=|s-t|\qquad (s,t\in[0,\ell]).
$$

Write $k(s)=\|c''(s)\|$ for the ambient curvature, using one-sided derivatives at the endpoints. The total turn of this traversal satisfies

$$
\Phi(c)=\int_0^\ell k(s)\,ds
\le \frac{\ell+2}{\varepsilon}
\le \frac{\pi+2}{\varepsilon}
\le \frac{100}{\varepsilon^2}.
$$

## Depends on

- [Convex bodies in $\mathbb R^n$](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Smooth embedded surfaces](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/recognising-a-sheet.md): the boundary of $K$.
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Curvature of a space curve](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/curvature.md)
- [Bending along arcs and across joints](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/joints.md): take a single smooth traversal.

## Proof depends on

- [Ambient regularity and first variation of intrinsic shortest surface paths](ambient-regularity-and-first-variation-of-intrinsic-shortest-surface-paths.md): this supplies a smooth curve with normal acceleration.
- [A closed convex set has a supporting plane at each boundary point](supporting-plane-at-a-boundary-point.md): the inner ball forces each such plane to be at distance at least $\varepsilon$ from the origin.
- [A surface that locally supports another is tangent to it](a-surface-locally-supporting-another-is-tangent-to-it.md): the supporting plane is the tangent plane.
- [Squared distance along a convex surface geodesic](squared-distance-along-a-convex-surface-geodesic.md): use the origin as the interior point.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Length bound by projection from the unit sphere](length-bound-by-projection-from-the-unit-sphere.md): project a comparison arc between the lifts along the outward normals.

## Sources

The bounds are derived here, including the estimate with numerator $\pi+2$.

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §§3B and 3E, pp. 29 and 31 (not read; unverified), for curvature and its integral.
- For dependence on the inner radius, Petrunin and Zamora Barrera, Theorem 15.27, p. 132 (not read; unverified). For the bound $100/\varepsilon^2$, Exercise 15.28(a–e), p. 133, and semisolution, p. 202 (not read; unverified).
