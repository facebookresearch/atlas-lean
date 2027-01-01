# Ambient regularity and first variation of intrinsic shortest surface paths

Let $S\subseteq\mathbb R^3$ be a smooth embedded surface without boundary. Let $d_S$ be the infimum of Euclidean lengths of continuous paths in $S$ joining the given points, with length defined by total variation. Suppose $\ell>0$ and $c:[0,\ell]\to S$ satisfies

$$
d_S(c(s),c(t))=|s-t|\qquad (s,t\in[0,\ell]).
$$

No differentiability of $c$ is assumed. Then $c$ is smooth as a curve in $\mathbb R^3$, with derivatives of all orders extending continuously to the endpoints from within the interval. At every time $t$, including the endpoints with one-sided derivatives,

$$
\|c'(t)\|=1,\qquad c''(t)\perp T_{c(t)}S,
$$

where $T_{c(t)}S$ is the linear tangent plane.

In any smooth regular chart $X:U\to S$ with $U\subseteq\mathbb R^2$ open, write $c(t)=X(x(t))$ while the curve lies in the chart. Write $\partial_i$ for the derivative in coordinate $i$ and $g_{ij}=\partial_i X\cdot\partial_j X$ for the coefficients of the induced metric. The coordinate functions satisfy the first variation equations for energy:

$$
\frac{d}{dt}\left(\sum_{j=1}^2g_{ij}(x(t))x'_j(t)\right)
=\frac12\sum_{j,k=1}^2\partial_i g_{jk}(x(t))x'_j(t)x'_k(t),\qquad i=1,2.
$$

## Depends on

- [Induced length distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist.md)
- [Geodesic segment](../../metric-geometry/geodesics-in-metric-spaces/is-geodesic-segment.md): use the intrinsic distance on the component containing the path.
- [Smooth embedded surfaces](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/recognising-a-sheet.md)
- [Smooth regular surface chart](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/is-surface-chart.md)
- [Tangent vectors of a surface](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/tangent-vectors.md)
- [Acceleration of a space curve](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/acceleration.md): take derivatives from within the path interval at its ends.
- [First fundamental form of a surface](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/first-fundamental-form-of-a-surface.md)

## Proof depends on

- [The length distance dominates the distance](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/edist-le-induced-length-edist.md): the ambient curve is $1$-Lipschitz.
- [The length distance is at most the length of any path](../../metric-geometry/geodesics-in-metric-spaces/induced-length-metric-and-length-spaces/induced-length-edist-le-e-variation-on.md)
- [Lipschitz maps are differentiable almost everywhere](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/rademacher-s-theorem/lipschitz-maps-are-differentiable-almost-everywh.md)
- [Lipschitz functions and absolute continuity](../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md): apply to each coordinate after extending it constantly beyond the endpoints.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Norm of an integral bounded by the integral of the norm](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): invert two components of the chart locally to recover Lipschitz coordinates.
- [Squared speed in surface coordinates](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/surface-chart-squared-speed.md)
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): vary Lipschitz coordinates with fixed endpoints.
- [Almost-everywhere derivative of an interval integral](../../../Analysis/real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): apply to the squared difference between the momentum and its continuous representative.
- [Positive definiteness of the chart Gram matrix](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/regular-chart-gram-positive.md)

## Sources

The regularity and coordinate equations are derived here. For smoothness of a shortest traversal parametrized by arc length:

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), Proposition 15.12, p. 128, and proof, pp. 150–151 (not read; unverified).
