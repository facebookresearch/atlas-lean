# Huisken's backward-heat-kernel monotonicity formula for MCF

Integrating the $n$-dimensional backward Euclidean heat kernel centered at $(x_0, t_0)$ over an $n$-dimensional hypersurface moving by mean curvature flow yields a nonincreasing Gaussian area whose time derivative vanishes identically if and only if the flow is a homothetically shrinking self-shrinker centered at $(x_0, t_0)$.

Let $M_t = F(M^n, t) \subset \mathbb{R}^{n+1}$ ($n \ge 1$) be a smooth solution of mean curvature flow $\partial_t F = \mathbf{H}$ on $[0, T)$ where $M^n$ is compact without boundary (or properly immersed with polynomial area growth so that boundary terms at spatial infinity vanish). Fix a spacetime center $(x_0, t_0) \in \mathbb{R}^{n+1} \times (0, \infty)$ and define the $n$-dimensional **backward heat kernel** for $t < t_0$ by

$$\rho_{x_0, t_0}(x, t) = \bigl(4\pi(t_0 - t)\bigr)^{-n/2} \exp\!\left(-\frac{|x - x_0|^2}{4(t_0 - t)}\right).$$

Then for every $t \in [0, \min(T, t_0))$,

$$\frac{d}{dt} \int_{M_t} \rho_{x_0, t_0}(x, t)\,d\mu_t = -\int_{M_t} \left|\mathbf{H}(x, t) + \frac{(x - x_0)^\perp}{2(t_0 - t)}\right|^2 \rho_{x_0, t_0}(x, t)\,d\mu_t \le 0,$$

where $(x - x_0)^\perp$ denotes the orthogonal projection of $x - x_0$ onto the normal line $T_x^\perp M_t$.

**Equality characterization.** The Gaussian area $\int_{M_t} \rho_{x_0, t_0}\,d\mu_t$ is constant on a nondegenerate subinterval $J \subseteq [0, \min(T, t_0))$ if and only if

$$\mathbf{H}(x, t) + \frac{(x - x_0)^\perp}{2(t_0 - t)} = 0 \qquad \text{for all } x \in M_t,\; t \in J,$$

meaning that $M_t - x_0 = \sqrt{t_0 - t}\,\Sigma$ evolves homothetically as a self-shrinker centered at $(x_0, t_0)$.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Riemannian volume](../../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- G. Huisken, [*Asymptotic behavior for singularities of the mean curvature flow*](https://doi.org/10.4310/jdg/1214444099), J. Differential Geom. 31 (1990), 285–299, §3, Theorem 3.1.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Birkhäuser, 2011, Ch. 3, §3.2, Theorem 3.2.2.
