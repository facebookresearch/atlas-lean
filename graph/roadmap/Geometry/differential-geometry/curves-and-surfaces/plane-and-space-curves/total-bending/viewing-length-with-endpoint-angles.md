# Viewing length with endpoint angles

Let $c:[a,b]\to\mathbb R^3$ be a smooth regular arc with $a<b$, and fix $o\notin c([a,b])$. Let $T=c'/\|c'\|$ and define

$$U(t)=\frac{c(t)-o}{\|c(t)-o\|},\qquad \alpha(t)=\arccos\langle U(t),T(t)\rangle\in[0,\pi].$$

Write $L(U)$ for the length travelled on the unit sphere, with multiplicity, and $\Phi(c)=\int\kappa\,ds$ for the total curvature in arclength $s$. The endpoint-corrected estimate to establish is

$$L(U)\le\Phi(c)+\alpha(a)-\alpha(b).$$

## Depends on

- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)
- [Bending along arcs and across joints](joints.md)
- [Angle metric on the unit sphere](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/sphere-angle-metric-space.md)

## Proof depends on

- [Radial angle change away from tangencies](radial-angle-away-from-tangencies.md)
- [Derivative of the norm along a curve](../../../../../Analysis/hilbert-spaces/derivatives-of-the-norm/norm-3.md)
- [Bounding the angle between two vectors via a third](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/bounding-the-angle-between-two-vectors-via-a-third.md)
- [Angle bounded by a multiple of chord length](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/angle-le-mul-norm-sub.md)
- [Absolute continuity of a 1-Lipschitz function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/absolutely-continuous-on-interval-and-e.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Expansion

Pass to unit speed and establish $\|U'\|=\sin(\alpha)/\|c-o\|$ even at radial tangencies. Show that $\alpha$ is Lipschitz on the compact interval and handle its derivative almost everywhere on the level sets $\alpha=0$ and $\alpha=\pi$. Extend the differential estimate almost everywhere before integrating. The semisolution leaves this step open.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), Proposition 2.11, pp. 19–20, §3E, Exercise 3.13, p. 32, and its semisolution, p. 188, for the differential estimate away from radial tangencies.
