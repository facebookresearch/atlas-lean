# A rotation criterion on circular level sets

Let $b\ge 0$ and $U=\{x\in\mathbb R^2:|x|>b\}$. Suppose a smooth diffeomorphism $F:U\to U$ preserves $V(x)=|x|^2$. If a smooth function $\mu:U\to (0,\infty)$ satisfies

$$
\mu(F(x))=\det(DF(x))\,\mu(x)\qquad (x\in U),
$$

then on every circle $C_R=\{x:|x|=R\}$ with $R>b$ there are a homeomorphism $h:C_R\to S^1$ and an angle $\theta$ such that $h(F(x))=R_\theta(h(x))$ for all $x\in C_R$. Here $S^1$ is the unit circle and $R_\theta$ is rotation about the origin. The angle may depend on $R$.

## Depends on

- [Diffeomorphism of class C^n](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): take the smooth case on $U$.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): require every order for $\mu$ on $U$.
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): form the differential in Cartesian coordinates.
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md): use its signed determinant.
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md): specify the change of coordinates on each circle.
- [Rotation through a prescribed angle](../../angles/euclidean-affine-spaces/oriented-angles/plane-rotations/rotation-through-an-angle.md): specify the model action on the unit circle.

## Proof depends on

- [Connectedness of the complement of a closed ball](../../../../Analysis/banach-spaces/normed-spaces/path-connectedness-in-normed-spaces/is-connected-compl-closed-ball.md): the domain of the planar first integral, including $b=0$.
- [Strict derivative of the squared norm](../../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): regularity of $V$ on $U$.
- [A Jacobian multiplier and the tangent field of a first integral](multiplier-and-tangent-field.md): preservation of the field $X(x)=2\mu(x)(-x_2,x_1)$.
- [Circular orbits of a positive multiple of the rotation field](circular-orbits.md): the periodic orbit with image $C_R$.
- [Elapsed time as a rotation coordinate on a periodic orbit](rotation-on-a-periodic-orbit.md): the inverse of the orbit parametrization gives $h$.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §3.4, Theorem 6 and equation (2), p. 10, restricted to the regular first integral $V(x)=|x|^2$ used in §4, pp. 11–12.
