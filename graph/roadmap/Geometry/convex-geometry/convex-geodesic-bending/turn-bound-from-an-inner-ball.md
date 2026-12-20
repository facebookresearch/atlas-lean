# Total turn bound from an inner ball

Let $K$ be a convex body in $\mathbb R^3$ with smooth boundary and $B(0,\varepsilon)\subseteq K\subseteq B(0,1)$, where $\varepsilon>0$ and both balls are open. Let $c:[0,\ell]\to\partial K$, $\ell>0$, be a unit-speed shortest path for the induced length distance on the boundary. Write $k(s)=\|c''(s)\|$ for its ambient curvature, with the endpoint values taken from within the interval. Then its total turn satisfies

$$\Phi(c)=\int_0^\ell k(s)\,ds\le\frac{100}{\varepsilon^2}.$$

The integral measures the given traversal, not a fixed period. The shortest-path assumption concerns the full interval.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Curvature of a space curve](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/curvature.md)
- [Bending along arcs and across joints](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/total-bending/joints.md)
- [Squared distance along a convex surface geodesic](squared-distance-along-a-convex-surface-geodesic.md)
- [Angle with the outward support normal](angle-with-the-outward-support-normal.md)
- [Length bound by projection from the unit sphere](length-bound-by-projection-from-the-unit-sphere.md)

## Proof depends on

- [Geodesics of a given speed on a set of times](../../metric-geometry/geodesics-in-metric-spaces/local-and-closed-geodesics/is-geodesic-on-with-speed.md)
- [Testing acceleration in the tangent plane](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/embedded-surface-geodesics/tangent-acceleration.md)
- [Stationary energy and shortest subarcs](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/embedded-surface-geodesics/energy-and-short-arcs.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

- Establish that the arclength parametrization of a shortest path is a smooth geodesic without assuming piecewise $C^1$ regularity (Petrunin and Zamora Barrera, Proposition 15.12, p. 128, proof in §18B, pp. 150–151). This gives the smooth curve with normal acceleration needed for the squared-distance identity.
- For $q(s)=\|c(s)\|^2$ establish $|q'|\le 2$. Use the radial identity with $p=0$, the lower bound on the cosine with the outward normal and $\|c(s)\|\ge\varepsilon$ to control the curvature term.
- Integrate on $[0,\ell]$ and justify the estimate $2\varepsilon^2\Phi(c)\le 2\ell-q'(\ell)+q'(0)$. Use the projected competitor to bound the length. No optimality of the numerical constant is required.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §§3B and 3E, pp. 29 and 31, for curvature and its integral; Proposition 15.12, p. 128, and proof, pp. 150–151, for smoothness of a shortest traversal in arclength; Theorem 15.27, p. 132, for dependence on the inner radius; Exercise 15.28(a–e), p. 133, and semisolution, p. 202, for the explicit bound.
