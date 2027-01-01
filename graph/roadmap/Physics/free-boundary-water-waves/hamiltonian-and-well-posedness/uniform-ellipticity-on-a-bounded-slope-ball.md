# Uniform ellipticity on a bounded slope ball

Let $d\ge 1$ be an integer. For $p\in\mathbb R^d$ put $w(p)=\sqrt{1+|p|^2}$ and $F(p)=p/w(p)$, the flux in the water-wave mean curvature. Write $DF(p)$ for its Fréchet derivative with respect to the slope. The norm and inner product are Euclidean.

For every $p,\xi\in\mathbb R^d$,

$$
\frac{|\xi|^2}{w(p)^3}
\le \xi\cdot DF(p)\xi
=\frac{(1+|p|^2)|\xi|^2-(p\cdot\xi)^2}{w(p)^3}
\le \frac{|\xi|^2}{w(p)}.
$$

For every real $M\ge 0$, the following bounds hold uniformly for all slopes $|p|\le M$ and all $\xi\in\mathbb R^d$:

$$
(1+M^2)^{-3/2}|\xi|^2\le \xi\cdot DF(p)\xi\le |\xi|^2.
$$

## Depends on

- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Derivative of the normalized water surface slope](derivative-of-the-normalized-water-surface-slope.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- The quadratic form and ellipticity bounds are derived here. For the flux convention only, see [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md) and its reference (not read; unverified).
