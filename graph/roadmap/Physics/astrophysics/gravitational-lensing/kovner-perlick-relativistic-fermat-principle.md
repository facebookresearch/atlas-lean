# Kovner–Perlick relativistic Fermat principle

In an arbitrary spacetime, the light rays connecting a source worldline to an observation event are exactly the lightlike curves that make the source-time functional stationary. This is the general-relativistic form of Fermat's principle; it requires no static or stationary symmetry and underlies the time-delay and image-counting theory of gravitational lensing.

Setting: Let $(M, g)$ be a time-oriented Lorentzian manifold (spacetime) of dimension $n \ge 3$. Fix an observation event $p \in M$ and a smooth embedded future-directed timelike curve $\gamma: \mathbb{R} \to M$, the source worldline, which does not pass through $p$ and is parametrized by a strictly increasing parameter $\tau$. A lightlike curve is a smooth curve $\lambda$ with $g(\dot\lambda, \dot\lambda) = 0$ and $\dot\lambda \ne 0$. Let $\mathcal{L}_{p,\gamma}$ be the set of past-directed lightlike curves $\lambda: [0, 1] \to M$ with $\lambda(0) = p$ and $\lambda(1) \in \gamma(\mathbb{R})$, and define the source-time functional $T: \mathcal{L}_{p,\gamma} \to \mathbb{R}$ by $\lambda(1) = \gamma(T(\lambda))$. A curve $\lambda \in \mathcal{L}_{p,\gamma}$ is a critical point of $T$ if $\frac{d}{ds}\big|_{s=0} T(\lambda_s) = 0$ for every smooth one-parameter family $(\lambda_s)$ in $\mathcal{L}_{p,\gamma}$ with $\lambda_0 = \lambda$.

**Theorem (Kovner 1990; Perlick 1990).** A curve $\lambda \in \mathcal{L}_{p,\gamma}$ is a critical point of the source-time functional $T$ if and only if $\lambda$ is, up to reparametrization, a lightlike geodesic of $(M, g)$. Equivalently, the light rays from the source to the observer are exactly the lightlike curves from $\gamma$ to $p$ along which the emission time is stationary.

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Future-null vectors](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/is-future-null.md)
- [Geodesic motion and proper time](../../physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md)

## Proof depends on

- [Geodesic motion and proper time](../../physical-cosmology/general-relativity-foundations/geodesic-motion-proper-time.md)

## Expansion

1. Define lightlike curves, the space $\mathcal{L}_{p,\gamma}$, and admissible variations; characterize their variation vector fields $Y$ along $\lambda$ by the linearized constraint $g(\dot\lambda, \nabla_t Y) = 0$, with $Y(0) = 0$ and $Y(1)$ tangent to $\gamma$.
2. Derive the first-variation formula: $\frac{dT}{ds}$ equals a nonzero multiple of $g(\dot\lambda(1), Y(1))/g(\dot\lambda(1), \dot\gamma)$, and rewrite $g(\dot\lambda, Y)$ at the endpoint as an integral along $\lambda$.
3. Show that every vector field $Y$ along $\lambda$ satisfying the linearized constraint and the endpoint conditions is the variation field of an admissible family, by solving a first-order ordinary differential equation for the lightlike condition.
4. Use a Lagrange-multiplier argument to show that criticality forces $\nabla_t \dot\lambda$ to be proportional to $\dot\lambda$, so that $\lambda$ is a pregeodesic and can be reparametrized as a lightlike geodesic.
5. Prove the converse: for a lightlike geodesic $g(\dot\lambda, Y)$ is constant along $\lambda$, vanishes at $p$, and hence the first variation of $T$ vanishes.
6. Compare with the thin-lens Fermat potential as the quasi-Newtonian limit of the source-time functional.

## Sources

- I. Kovner, *Fermat principle in arbitrary gravitational fields*, The Astrophysical Journal **351**, 114–120 (1990). doi:10.1086/168450. Formulation of Fermat's principle in arbitrary spacetimes in terms of arrival time along a worldline.
- V. Perlick, *On Fermat's principle in general relativity. I. The general case*, Classical and Quantum Gravity **7**, 1319–1331 (1990). Rigorous proof that the critical points of the arrival-time functional are exactly the lightlike geodesics.
- V. Perlick, *Gravitational lensing from a spacetime perspective*, Living Reviews in Relativity **7**, 9 (2004). doi:10.12942/lrr-2004-9. Section 2.9, Fermat's principle for light rays.
