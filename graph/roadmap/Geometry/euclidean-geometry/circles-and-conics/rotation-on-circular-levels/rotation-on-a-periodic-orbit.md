# Elapsed time as a rotation coordinate on a periodic orbit

Let $U\subseteq\mathbb R^n$ be nonempty, open and connected, with $n\ge 1$. Suppose $X:U\to\mathbb R^n$ is a $C^1$ vector field and $F:U\to U$ is a smooth diffeomorphism satisfying

$$
DF(x)X(x)=X(F(x))\qquad(x\in U).
$$

Let $\gamma:\mathbb R\to U$ be a nonconstant solution of $\gamma'=X(\gamma)$. Let $T$ be its least positive period, the smallest $T>0$ such that $\gamma(t+T)=\gamma(t)$ for every $t\in\mathbb R$. Suppose its image $\Gamma$ satisfies $F(\Gamma)=\Gamma$. Choose any $\tau\in\mathbb R$ with $\gamma(\tau)=F(\gamma(0))$.

Then $F(\gamma(t))=\gamma(t+\tau)$ for every $t\in\mathbb R$. On the unit circle $S^1\subset\mathbb C$, the rule

$$
H(e^{2\pi i t/T})=\gamma(t)\qquad(t\in\mathbb R)
$$

defines a homeomorphism $H:S^1\to\Gamma$ satisfying

$$
F\circ H=H\circ R_{2\pi\tau/T},
$$

where $R_\theta(z)=e^{i\theta}z$ is rotation through the signed angle $\theta$ in radians.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the domain $U$ with its subspace topology.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the $C^1$ hypothesis on $X$.
- [Diffeomorphism of class C^n](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): smoothness of $F$ and its inverse.
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the differential in the field identity.
- [Global integral curve](../../../differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/integral-curve-of-a-vector-field/global-integral-curve.md): the trajectory in $U$ defined for every real time.
- [Complex exponential in real coordinates](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): write points of $S^1$ using their angles.
- [Homeomorphism](../../../../Topology/topological-spaces/homeomorphism.md): give $\Gamma$ the subspace topology.
- [Rotation through a prescribed angle](../../angles/euclidean-affine-spaces/oriented-angles/plane-rotations/rotation-through-an-angle.md): interpret the angle modulo $2\pi$.

## Proof depends on

- [Commutation with the flow of a preserved vector field](commutation-with-the-flow.md): transport the trajectory through $\gamma(0)$ by $F$.
- [Composition of flow maps](../../../differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md): translation of the time parameter and comparison of return times.
- [Equality of unit-circle exponentials](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): identify the times representing the same point on the dial.
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md): compactness of the time interval $[0,T]$ and the unit circle.
- [Quotient-map theorem for compact spaces](../../../../Topology/compactness/maps-from-compact-to-hausdorff/quotient-map.md): the circle parametrization on $[0,T]$.
- [Continuity via a quotient map](../../../../Topology/topological-spaces/inducing-maps-embeddings-and-quotient-maps/quotient-map-universal-property.md): continuity of $H$ across the initial point.
- [Homeomorphism criterion for compact spaces](../../../../Topology/compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md): continuity of the inverse.
- [Successive rotations add their angles](../../angles/euclidean-affine-spaces/oriented-angles/plane-rotations/composition.md): the rotation corresponding to the time shift.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*Studying discrete dynamical systems through differential equations*](https://arxiv.org/abs/math/0702121v2), *Journal of Differential Equations* 244 (2008), 630–648, arXiv v2, §1, pp. 2–4, Theorem 1(b); §2, Proposition 6, p. 7 (the common time shift); §3, proof of Theorem 1(b), pp. 12–13 (the parametrization and conjugacy).
