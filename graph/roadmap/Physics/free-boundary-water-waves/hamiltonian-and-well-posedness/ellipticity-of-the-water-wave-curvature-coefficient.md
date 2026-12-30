# Ellipticity of the water-wave curvature coefficient

In the [mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md), the vector field inside the divergence is $F(\nabla\eta)$, where $\eta$ is the surface elevation. For an integer $d\ge1$ and a slope $p\in\mathbb R^d$, set

$$
w(p)=\sqrt{1+|p|^2},\qquad F(p)=\frac{p}{w(p)}.
$$

Use the Euclidean norm and inner product. The [Fréchet derivative](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) of $F$ at $p$ is the symmetric linear map

$$
DF(p)h=\frac{h}{w(p)}-\frac{p\,(p\cdot h)}{w(p)^3},\qquad h\in\mathbb R^d.
$$

For every $\xi\in\mathbb R^d$ its quadratic form satisfies

$$
\frac{|\xi|^2}{w(p)^3}
\le \xi\cdot DF(p)\xi
=\frac{(1+|p|^2)|\xi|^2-(p\cdot\xi)^2}{w(p)^3}
\le \frac{|\xi|^2}{w(p)}.
$$

In particular, on any slope ball $|p|\le M$ with $M\ge0$, the lower and upper bounds can be taken to be $(1+M^2)^{-3/2}|\xi|^2$ and $|\xi|^2$, respectively.

## Depends on

- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Fréchet derivative of a square root](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/frechet-derivative-of-a-square-root.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

- The derivative of the flux as a symmetric linear map on the slope space.
- The two pointwise quadratic-form inequalities and the uniform ellipticity constants for bounded slopes.

## Sources

- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md), for the flux convention. The derivative and ellipticity bounds are derived here.
