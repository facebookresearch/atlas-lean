# Length bound by projection from the unit sphere

Let $K$ be a convex body in $\mathbb R^3$ with smooth boundary and $B(0,\varepsilon)\subseteq K\subseteq B(0,1)$, where $\varepsilon>0$ and both balls are open. Let $c:[0,\ell]\to\partial K$, $\ell>0$, be a unit-speed shortest path for the induced length distance on the boundary. Then $\ell\le\pi$. The endpoints need not realize the diameter.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)

## Proof depends on

- [Orienting a smooth surface in three-space](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/orientation-of-an-embedded-surface.md)
- [Comparing the bending of sheets in one-sided contact](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/support-comparison.md)
- [Following a great circle past its shortest arc](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/round-sphere-paths/great-circle-motion.md)
- [Nearest points coincide with the convex projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-of-is-nearest-point.md)
- [Variational inequality for the convex projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-variational.md)
- [The convex projection is $1$-Lipschitz](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/lipschitz-with-convex-projection.md)
- [The length distance is at most the length of any path](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-le-e-variation-on.md)

## Expansion

- At each $x\in\partial K$, obtain a supporting plane for the closed convex set $K$ (Lemma A.18, p. 179). Show that smoothness makes this the tangent plane, so the outward unit normal $N(x)$ satisfies $\langle z-x,N(x)\rangle\le 0$ for every $z\in K$.
- Lift each endpoint $x$ along its outward normal ray to the unit sphere. Use the support inequality to show that the lift projects back to $x$ under nearest-point projection onto $K$. Verify that the entire connecting arc projects into the boundary. Compare lengths using a shorter great-circle arc, allowing either semicircle for antipodal lifts.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), Exercise 15.28(d), p. 133, and semisolution, p. 202; Lemma 14.3 and the projection argument in Theorem 14.4, pp. 120–121; Observation 2.22, pp. 24–25, for spherical distance; Lemma A.18, p. 179, for the supporting plane.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, PDF dated 23 April 2026, §8.6, Proposition 8.20, p. 351, for the great-circle description of spherical geodesics.
