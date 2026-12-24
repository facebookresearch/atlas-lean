# Angle with the outward support normal

Let $K$ be a convex body in $\mathbb R^3$ with smooth boundary and $B(0,\varepsilon)\subseteq K\subseteq B(0,1)$, where $\varepsilon>0$ and both balls are open. Let $c:[0,\ell]\to\partial K$, $\ell>0$, be a unit-speed shortest path for the induced length distance on the boundary. At time $s$, let $\theta(s)$ be the angle in $[0,\pi]$ between the outward unit normal $N(s)$ at $c(s)$ and the vector $c(s)$ from the origin. Then

$$\cos\theta(s)\ge\varepsilon\qquad(0\le s\le\ell).$$

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md)
- [Orienting a smooth surface in three-space](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/orientation-of-an-embedded-surface.md)
- [The angle from the normalised inner product](../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)

## Proof depends on

- [Comparing the bending of sheets in one-sided contact](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/support-comparison.md)

## Expansion

- At each $x\in\partial K$, obtain a supporting plane for the closed convex set $K$ (Lemma A.18, p. 179). Show that smoothness makes this the tangent plane, so the outward unit normal $N(x)$ satisfies $\langle z-x,N(x)\rangle\le 0$ for every $z\in K$.
- Use closedness to pass from $tN(s)\in K$ for $0<t<\varepsilon$ to $\varepsilon N(s)\in K$. Apply the inequality at $x=c(s)$ to this point. Compare the support distance $\langle c(s),N(s)\rangle$ and the radius $\|c(s)\|$ separately.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), Theorem 15.27 and Exercise 15.28(a), pp. 132–133, and semisolution, p. 202; Appendix A, p. 176, for the ball convention and Lemma A.18, p. 179, for supporting planes.
