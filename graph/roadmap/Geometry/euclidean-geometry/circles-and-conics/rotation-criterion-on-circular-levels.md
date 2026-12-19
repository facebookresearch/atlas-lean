# A rotation criterion on circular level sets

Let $b\ge 0$ and $U=\{x\in\mathbb R^2:|x|>b\}$. Suppose a smooth diffeomorphism $F:U\to U$ preserves $V(x)=|x|^2$. If a smooth function $\mu:U\to (0,\infty)$ satisfies

$$
\mu(F(x))=\det(DF(x))\,\mu(x),
$$

then on every circle $C_R=\{|x|=R\}$ with $R>b$ there are a homeomorphism $h:C_R\to S^1$ and an angle $\theta$ such that $h(F(x))=R_\theta(h(x))$ for all $x\in C_R$. Here $S^1$ is the unit circle and $R_\theta$ is rotation about the origin. The angle may depend on $R$.

## Depends on

- [Diffeomorphism of class C^n](../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): take the smooth case on $U$.
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): form the differential in Cartesian coordinates.
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md): use its signed determinant.
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md): specify the change of coordinates on each circle.
- [Rotation through a prescribed angle](../angles/euclidean-affine-spaces/oriented-angles/plane-rotations/rotation-through-an-angle.md): specify the model action on the unit circle.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): obtain local solutions and uniqueness for the smooth tangent field.
- [Compact return criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md): continue a trajectory that stays on one compact circle.

## Expansion

- For the positive quarter-turn $J$, use the vector field $X=\mu J\nabla V$. Verify $DF(x)X(x)=X(F(x))$ from the two hypotheses and use uniqueness to commute $F$ with the flow.
- Check that $X$ runs around each circle in finite positive time. Use elapsed time modulo one full period as a coordinate, prove it gives a homeomorphism to the unit circle and show that $F$ adds the same time at every point of the orbit.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §3.4, Theorem 6 and equation (2), p. 10, restricted to the regular first integral $V(x)=|x|^2$ used in §4, pp. 11–12.
