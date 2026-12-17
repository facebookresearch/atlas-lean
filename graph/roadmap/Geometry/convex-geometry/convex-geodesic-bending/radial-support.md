# Bounding turn by distance from an interior point

Let $c:[0,\ell]\to\partial K$ be a unit-speed geodesic on the smooth boundary of a convex body in Euclidean three-space. Put $k=|c''|$ and let $N$ be the outward unit normal along $c$. Its acceleration is $-kN$: it is normal, and the tangent plane supports the body, so a boundary curve bends towards the inner half-space or has zero normal acceleration. No strict convexity is needed. The distance calculation holds along any such geodesic; the bound on total turn below is for an arc that is shortest between its endpoints.

## Expansion

- For an interior point $p$, write $h_p=\langle c-p,N\rangle$ for the distance from $p$ to the supporting tangent plane and $q=|c-p|^2$. Then $q''=2-2kh_p\le2$. This concerns squared **Euclidean** distance to $p$, not intrinsic distance along the boundary.
- Suppose $B(0,\varepsilon)\subseteq K\subseteq B(0,1)$ for $\varepsilon>0$, where the balls are open. Since $K$ is closed it contains $\varepsilon N$; the supporting-plane inequality gives $h_0\ge\varepsilon$. Thus the cosine of the angle $\theta$ between $N$ and $c$ is $h_0/|c|\ge\varepsilon$. For $p=0$ one also has $|q'|=2|\langle c,c'\rangle|\le2$.
- If $c$ is shortest in the boundary length metric, then $\ell\le\pi$. Lift each endpoint along its outward supporting ray to the enclosing unit sphere. A shorter great-circle arc between the lifts (either semicircle for antipodes) projects under nearest-point projection onto $K$ to a boundary competitor, without increasing its length.
- In this setting the turn of the shortest arc satisfies $\Phi(c)\le100/\varepsilon^2$ (Exercise 15.28(e)). Here $\Phi(c)=\int_0^\ell k\,ds$ on the actual interval, not the [fixed-period integral](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/total-curvature.md) for a periodic knot. Indeed $|c|\ge\varepsilon$ and $\cos\theta\ge\varepsilon$, so integrating $q''=2-2k|c|\cos\theta$ gives $2\varepsilon^2\Phi(c)\le 2\ell-(q'(\ell)-q'(0))\le 2\pi+4$. The stated coefficient is not claimed sharp. The endpoints need not realise the diameter.

## Depends on

- [Convex bodies](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Curvature of a space curve](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/curvature.md)
- [Boundary distance realised along a whole segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md) (needed only for the shortest-arc bound)
- [Local geodesics at fixed speed](../../metric-geometry/geodesics-in-metric-spaces/local-and-closed-geodesics/is-geodesic-on-with-speed.md) (for the boundary length metric)

## Proof depends on

- [Nearest-point projection is nonexpansive](../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [The supporting inequality for a projection](../../../Analysis/hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/convex-projection-variational.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), Exercise 15.22, p. 131; Theorem 15.27, p. 132 (a bound depending on the inner radius); Exercise 15.28(a–e), p. 133 (the explicit bound), and semisolutions pp. 201–202 (the support, projection and integration arguments).
- F. Paulin, [*Introduction topologique à la géométrie*, M1, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Theorem 8.16, pp. 346–350 (normal acceleration for arclength motion that is locally shortest), and Proposition 8.20, p. 351 (great circles). These supply the geodesic background, not the convex-body estimate.
