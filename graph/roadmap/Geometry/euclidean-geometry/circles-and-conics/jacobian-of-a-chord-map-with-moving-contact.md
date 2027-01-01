# The Jacobian of a chord map with moving contact

Let $U\subseteq\mathbb R^2$ be open, with the Euclidean norm $|\cdot|$. Suppose $F,Z:U\to\mathbb R^2$ satisfy the following conditions for each $u\in U$:

- $|F(u)|=|u|$ and $F(u)\ne u$.
- The contact point $Z(u)$ lies in the open segment from $u$ to $F(u)$, meaning $Z(u)=(1-q)u+qF(u)$ for some $0<q<1$.

Fix $x\in U$ where both maps are differentiable. Suppose every vector $DZ(x)[v]$, for $v\in\mathbb R^2$, is a scalar multiple of $F(x)-x$. Set $s=|x-Z(x)|$ and $t=|F(x)-Z(x)|$. Then the signed determinant of the planar derivative satisfies

$$
\det DF(x)=\frac{t}{s}.
$$

## Depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)

## Proof depends on

- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Linear approximation of a bounded bilinear map](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-bounded-bilinear-map/linear-approximation-of-a-bounded-bilinear-map.md)
- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)
- [The determinant of a linear map is the determinant of its matrix in any basis](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)
- [Determinant of a two-by-two matrix](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-fin-two.md)

## Expansion

- The differential constraints for the two endpoints and the moving contact point.
- The signed determinant formula, including chords through the origin.

## Sources

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) and [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md), for the differential and determinant conventions. The chord formula is derived here.
