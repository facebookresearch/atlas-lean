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

- [The two tangent choices on a Poncelet circle](poncelet-map-on-concentric-levels.md): specify the branch and its domain.
- [Power of a point with respect to a sphere](power-of-a-point/power-of-a-point.md): $g$ is the power with respect to $D$.
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): take the two coordinate derivatives of the planar map.
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md): use the signed determinant of the differential.

## Proof depends on

- [Tangent length and the power of a point](power-of-a-point/tangent-length-and-power.md): identify the positive square roots of the powers at the two endpoints with their distances to the contact point.

## Expansion

- Express the second intersection using the direction of the tangent and the equation of the outer circle. Verify that the chosen square root selects the forward branch on the full region, including when $a=0$.
- Differentiate in the two planar coordinates and simplify the determinant. Keep track of the sign and justify division by each tangent length using strict nesting.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §3.4, equation (2), p. 10, and §4, equation (3) and the multiplier calculation, pp. 11–12, with the inner quadratic specialized to a circle.
