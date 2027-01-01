# Radial parametrization of a smooth convex surface

Let $C\subseteq\mathbb R^3$ be compact and convex with smooth embedded boundary, and fix an interior point $o$.
Write $S^2$ for the unit sphere in $\mathbb R^3$. For $u\in S^2$, let $\rho(u)$ be the unique positive number such that $o+\rho(u)u\in\partial C$.

The radial projection

$$
P:\partial C\longrightarrow S^2,\qquad P(x)=\frac{x-o}{\|x-o\|}
$$

is a diffeomorphism. Its inverse is

$$
P^{-1}(u)=o+\rho(u)u,
$$

and the radius function $\rho:S^2\to(0,\infty)$ is smooth.

## Depends on

- [Convex set](../../convex-set.md)
- [A ray from an interior point meets a compact convex boundary once](unique-ray-endpoint-from-interior.md)
- [Smooth regular surface chart](../../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/is-surface-chart.md)
- [The unit sphere is an analytic manifold](../../../differential-geometry/differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/the-unit-sphere-is-an-analytic-manifold.md)
- [Diffeomorphism of class $C^n$](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)

## Proof depends on

- [A transverse boundary point on each ray from an interior origin](a-transverse-boundary-point-on-each-ray-from-an-interior-origin.md)
- [The tangent space of the sphere is an orthogonal complement](../../../differential-geometry/differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/sphere-tangent-space-orthogonal-complement.md)
- [Injective derivative in equal dimensions gives a local diffeomorphism](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-injective-mfderiv.md)
- [A bijective local diffeomorphism is a diffeomorphism](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/local-diffeomorphism/bijective-local-diffeo-is-a-diffeomorphism.md)

## Sources

The smooth parametrization is derived here in the setting of the following reference.

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), arXiv:2012.11814v7, §12D, Theorem 12.14 and Exercise 12.15(b), p. 108, with its semisolution, p. 197 (not read; unverified).
