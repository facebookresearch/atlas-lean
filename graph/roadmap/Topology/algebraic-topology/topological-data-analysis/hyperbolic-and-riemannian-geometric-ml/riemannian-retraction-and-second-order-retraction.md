# Retraction and second-order retraction on a Riemannian manifold

A retraction on a smooth manifold $M$ is a smooth map $R \colon \mathcal{D} \subseteq TM \to M$ that agrees with the exponential map to first order at every zero tangent vector, enabling computationally tractable first-order optimization updates on manifolds.

Let $M$ be a smooth finite-dimensional manifold with tangent bundle $TM$ and zero section $0_x \in T_x M$. A *retraction* on $M$ is a smooth map $R \colon \mathcal{D} \to M$ defined on an open neighborhood $\mathcal{D} \subseteq TM$ of the zero section whose restriction $R_x = R|_{T_x M \cap \mathcal{D}}$ satisfies at every $x \in M$:

**Centering.** $R_x(0_x) = x$.

**Local rigidity (first-order agreement).** Under the canonical identification $T_{0_x}(T_x M) \cong T_x M$, the differential at $0_x$ is the identity,

$$DR_x(0_x) = \operatorname{id}_{T_x M}.$$

When $(M, g)$ is a Riemannian manifold with Levi-Civita connection $\nabla$, $R$ is a *second-order retraction* if additionally every curve $c(t) = R_x(t v)$ ($v \in T_x M$) has zero initial covariant acceleration, $\left.\frac{D}{dt}\right|_{t=0} \dot{c}(t) = 0$. The Riemannian exponential map $\exp_x$ (Boumal 2023, §10.2; such as the closed-form [Poincaré ball exponential](poincare-ball-mobius-gyrovector-and-exp-log.md) and [Lorentz hyperboloid exponential](lorentz-hyperboloid-exp-log-and-parallel-transport.md)) is a second-order retraction, and on an embedded submanifold $M \subset \mathbb{R}^D$ endowed with the induced Euclidean metric, metric projection $R_x(v) = \operatorname{Proj}_M(x + v)$ is a second-order retraction on a tubular neighborhood (Boumal 2023, §5.12, Propositions 5.54–5.55).

## Depends on

- [Is Riemannian Exp](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/is-riemannian-exp.md)
- [Has Covariant Deriv Along](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)
- [Poincaré ball Möbius gyrovector operations and exponential/logarithmic maps](poincare-ball-mobius-gyrovector-and-exp-log.md)
- [Lorentz hyperboloid tangent projection, exponential/logarithmic maps, and parallel transport](lorentz-hyperboloid-exp-log-and-parallel-transport.md)

## Proof depends on

None.

## Sources

- P.-A. Absil, R. Mahony, and R. Sepulchre, [*Optimization Algorithms on Matrix Manifolds*](https://doi.org/10.1515/9781400830244), Princeton University Press, 2008, Chapter 4, Definition 4.1.1 (p. 55) and Proposition 5.5.5.
- N. Boumal, [*An Introduction to Optimization on Smooth Manifolds*](https://doi.org/10.1017/9781009166164), Cambridge University Press, 2023, Chapter 3, Definition 3.47; Chapter 5, Definition 5.42 and §5.12 (Propositions 5.54–5.55); and Chapter 10, §10.2 (Proposition 10.18).
