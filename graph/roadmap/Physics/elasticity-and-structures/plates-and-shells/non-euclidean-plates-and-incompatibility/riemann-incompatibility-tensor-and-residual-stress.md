# Riemann curvature incompatibility and positive residual stress

A smooth target metric $\bar g$ on a simply connected three-dimensional elastic domain admits a stress-free isometric immersion into Euclidean space if and only if its Riemann curvature tensor vanishes identically; any nonvanishing curvature forces strictly positive infimal elastic energy.

**Theorem.** Let $\Omega \subset \mathbb{R}^3$ be a bounded, connected, simply connected open set with Lipschitz boundary, let $\bar g \colon \overline{\Omega} \to \operatorname{Sym}^+_3(\mathbb{R})$ be a $C^\infty$ Riemannian target metric with Riemann curvature tensor $R_{\bar g}$, and let $\mathcal{E}_{\bar g}$ be the non-Euclidean elastic energy with $W = 0$ on $\mathrm{SO}(3)$ and $W \ge c_0 \operatorname{dist}^2(\cdot, \mathrm{SO}(3))$ ($c_0 > 0$).

**1. (Stress-free immersion criterion.)** There exists a smooth orientation-preserving immersion $y \colon \Omega \to \mathbb{R}^3$ satisfying $\nabla y^{\mathsf{T}} \nabla y = \bar g$ everywhere on $\Omega$ (hence $\mathcal{E}_{\bar g}[y] = 0$) if and only if $R_{\bar g} \equiv 0$ on $\Omega$.

**2. (Strictly positive residual elastic energy.)** If $R_{\bar g}(x_0) \neq 0$ at some point $x_0 \in \Omega$, then no orientation-preserving $W^{1,2}(\Omega; \mathbb{R}^3)$ deformation satisfies $\nabla y^{\mathsf{T}} \nabla y = \bar g$ almost everywhere, and

$$
\inf_{y \in W^{1,2}(\Omega; \mathbb{R}^3)} \mathcal{E}_{\bar g}[y] > 0.
$$

Thus a non-flat target metric imposes an intrinsic geometric obstruction to a stress-free state even in the complete absence of external loads or boundary constraints.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Riemann curvature endomorphism](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Euclidean space is flat](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature-vector-space.md)

## Proof depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Riemann curvature endomorphism](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Euclidean space is flat](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/riemann-curvature-vector-space.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- P. G. Ciarlet, *An Introduction to Differential Geometry with Applications to Elasticity* (Springer, 2005), Chapter 1, Theorem 1.6-1, [doi:10.1007/1-4020-4248-5](https://doi.org/10.1007/1-4020-4248-5).
- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", *ESAIM: Control, Optimisation and Calculus of Variations* 17 (2011), 1158–1173, Theorem 1.2 and Section 2, [doi:10.1051/cocv/2010039](https://doi.org/10.1051/cocv/2010039).
- E. Efrati, E. Sharon, and R. Kupferman, "Elastic theory of unconstrained non-Euclidean plates", *Journal of the Mechanics and Physics of Solids* 57 (2009), 762–775, Section 2, [doi:10.1016/j.jmps.2008.12.004](https://doi.org/10.1016/j.jmps.2008.12.004).
