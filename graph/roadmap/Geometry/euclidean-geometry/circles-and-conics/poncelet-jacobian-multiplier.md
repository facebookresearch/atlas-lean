# The Jacobian multiplier for the Poncelet map

Let $D$ have center $a\in\mathbb R^2$ and radius $r>0$. For $|x|>|a|+r$, let $P(x)$ be the first counterclockwise tangent endpoint on the circle about the origin through $x$, with tangency to $D$. Set

$$
g(x)=|x-a|^2-r^2,\qquad \mu(x)=\sqrt{|x|^2 g(x)}.
$$

The smooth positive function $\mu$ satisfies

$$
\mu(P(x))=\det(DP(x))\,\mu(x).
$$

Here $DP$ differentiates the map on the open region, not just its restriction to one circle.

## Depends on

- [The two tangent choices on a Poncelet circle](poncelet-map-on-concentric-levels.md)
- [Power of a point with respect to a sphere](power-of-a-point/power-of-a-point.md)
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [The Jacobian of a chord map with moving contact](jacobian-of-a-chord-map-with-moving-contact.md)
- [Tangent length and the power of a point](power-of-a-point/tangent-length-and-power.md)
- [Strict derivative of the squared distance to a point](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-dist-sq.md)
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Locally polynomial maps have all differentiability orders](../../../Analysis/calculus-in-normed-spaces/smooth-maps/smoothness-of-polynomial-maps/locally-polynomial-maps-have-all-differentiabili.md)
- [Composition of continuously differentiable maps on sets](../../../Analysis/calculus-in-normed-spaces/smooth-maps/composition-on-sets.md)

## Expansion

- The contact point of the chosen tangent, its position on the chord and its differential on the open region.
- Positivity and smoothness of $\mu$ and the signed multiplier identity, including $a=0$.

## Sources

- [The two tangent choices on a Poncelet circle](poncelet-map-on-concentric-levels.md) and [Power of a point with respect to a sphere](power-of-a-point/power-of-a-point.md), for the branch and power conventions. The proof of the multiplier identity for circles is derived here.
- Original attribution: A. Cima, A. Gasull and V. Mañosa, *On Poncelet’s Maps*, *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv:0812.2588v1, §3.4, equation (2), p. 10, and §4, equation (3) and the multiplier calculation, pp. 11–12 (not read; unverified).
