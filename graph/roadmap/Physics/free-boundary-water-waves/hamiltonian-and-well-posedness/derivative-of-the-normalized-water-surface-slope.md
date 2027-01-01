# Derivative of the normalized water surface slope

Let $d\ge 1$ be an integer. Use the Euclidean norm $|\cdot|$ and inner product $\cdot$ on $\mathbb R^d$. For a slope $p\in\mathbb R^d$, define

$$
w(p)=\sqrt{1+|p|^2},\qquad F(p)=\frac{p}{w(p)}.
$$

For a smooth water surface with elevation $\eta\colon\mathbb R^d\to\mathbb R$ at horizontal position $x$, the mean curvature is $\nabla_x\cdot F(\nabla_x\eta)$.

At every $p$, including $p=0$, the Fréchet derivative of $F$ is the linear map

$$
DF(p)h=\frac{h}{w(p)}-\frac{p\,(p\cdot h)}{w(p)^3},\qquad h\in\mathbb R^d.
$$

It is symmetric: $k\cdot DF(p)h=h\cdot DF(p)k$ for all $h,k\in\mathbb R^d$.

## Depends on

- [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [Fréchet derivative of a square root](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/frechet-derivative-of-a-square-root.md)
- [Linear approximation of a bounded bilinear map](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-bounded-bilinear-map/linear-approximation-of-a-bounded-bilinear-map.md): scalar multiplication of a vector.

## Sources

- The derivative and symmetry are derived here. For the flux convention only, see [Mean curvature of a water-wave surface](mean-curvature-of-a-water-wave-surface.md) and its reference (not read; unverified).
