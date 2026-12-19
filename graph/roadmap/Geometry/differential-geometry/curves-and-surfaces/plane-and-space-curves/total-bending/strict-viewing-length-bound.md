# Strict viewing length bound on an arc

Let $c:[a,b]\to\mathbb R^3$ be a smooth regular arc with $a<b$, and let $o\notin c([a,b])$. The spherical path $U(t)=(c(t)-o)/\|c(t)-o\|$ satisfies

$$L(U)<\Phi(c)+\pi,$$

where $L(U)=\int_a^b\|U'(t)\|\,dt$ is Euclidean arc length with multiplicity and $\Phi(c)=\int\kappa\,ds$ is total curvature in arclength $s$.

## Depends on

- [Bending along arcs and across joints](joints.md)
- [Length of a $C^1$ curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Unit-speed parametrisation of a regular space curve](../regular-curve-unit-speed-parametrisation.md)
- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)
- [Radial angle change away from tangencies](radial-angle-away-from-tangencies.md)
- [Derivative of the norm along a curve](../../../../../Analysis/hilbert-spaces/derivatives-of-the-norm/norm-3.md)
- [Bounding the angle between two vectors via a third](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/triangle-inequality-for-angles/bounding-the-angle-between-two-vectors-via-a-third.md)
- [Angle le mul norm sub](../../../../euclidean-geometry/solid-and-spherical/spherical-geometry/spherical-metric-and-its-isometries/angle-le-mul-norm-sub.md)
- [Absolute continuity of a Lipschitz map on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-of-a-lipschitz-map-on-an-interval.md)
- [Almost everywhere differentiability within a set](../../../../../Analysis/real-functions/multivariable-calculus/almost-everywhere-differentiability-within-a-set.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Gronwall inequality in integral form](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

- Let $T(t)$ be the forward unit tangent, $\alpha(t)=\arccos\langle U(t),T(t)\rangle$ and $s$ increasing arclength measured from $a$. The stronger endpoint estimate remains an expansion target:

    $$L(U)\le\Phi(c)+\alpha(a)-\alpha(b).$$

- Derive $\|dU/ds\|=\sin(\alpha)/\|c-o\|$ and establish that $\alpha$ is Lipschitz. Use almost-everywhere differentiability on the interval and treat the contacts $\alpha=0,\pi$ separately before integrating the radial angle estimate.
- To exclude equality in the bound with $+\pi$, examine the endpoint case $\alpha(a)=\pi$, $\alpha(b)=0$. For $y=\pi-\alpha$ and $m=\min\|c-o\|$, seek $dy/ds\le y/m$ almost everywhere under the equality hypothesis and apply integral Gronwall from $y(0)=0$.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), Proposition 2.11, pp. 19–20 (increasing arclength), §3E, Exercise 3.13, p. 32 (strict bound), and its semisolution, p. 188 (differential estimate away from radial tangencies, not the endpoint estimate).
