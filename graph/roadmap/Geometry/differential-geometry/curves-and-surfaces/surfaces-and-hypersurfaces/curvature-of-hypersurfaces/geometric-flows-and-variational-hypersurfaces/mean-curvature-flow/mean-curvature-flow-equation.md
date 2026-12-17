# Mean curvature flow of hypersurfaces

Mean curvature flow is the geometric evolution equation $\partial_t F = \mathbf{H} = -H\nu = \Delta_{g(t)} F$ deforming a smooth immersed hypersurface $M^n \subset \mathbb{R}^{n+1}$ in the normal direction with velocity equal to its mean curvature vector.

Let $M^n$ be a smooth $n$-dimensional manifold without boundary ($n \ge 1$) and let $I \subseteq \mathbb{R}$ be an interval. A smooth one-parameter family of immersions $F : M^n \times I \to \mathbb{R}^{n+1}$ is a solution of **mean curvature flow (MCF)** if

$$\frac{\partial F}{\partial t}(p, t) = \mathbf{H}(p, t) = \Delta_{g(t)} F(p, t) \qquad \text{for all } (p, t) \in M^n \times I,$$

where $g(t) = F(\cdot, t)^* g_{\mathrm{eucl}}$ is the induced Riemannian metric on $M^n$, $\Delta_{g(t)}$ is its analyst Laplace–Beltrami operator applied coordinatewise, and $\mathbf{H}$ is the mean curvature vector.

When $M_t = F(M^n, t)$ is two-sided with chosen unit normal $\nu$ (outward for a closed embedded hypersurface) and second fundamental form $h(X, Y) = \langle D_X \nu, Y \rangle$, the scalar mean curvature is the sum of principal curvatures $H = \operatorname{tr}_{g(t)}(h) = \sum_{i=1}^n \kappa_i$ (so $H = n/R$ on the round sphere $S^n(R)$), $\mathbf{H} = -H\nu$ is invariant under reversing $\nu$, and the flow reads

$$\frac{\partial F}{\partial t} = -H \nu.$$

**Short-time existence and uniqueness.** If $M^n$ is compact without boundary and $F_0 : M^n \to \mathbb{R}^{n+1}$ is a smooth immersion, there exists $T > 0$ such that the PDE $\partial_t F = \mathbf{H} = \Delta_{g(t)} F$ with $F(\cdot, 0) = F_0$ has a unique smooth solution on $[0, T)$ (and as a geometric hypersurface evolution whose normal velocity equals $\mathbf{H}$, the flow is unique up to time-dependent reparametrization).

## Depends on

- [Second fundamental form of a level set](../../curvature-of-regular-level-sets/level-set-second-fundamental-form.md)
- [Mean curvature of a level set](../../curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Mean curvature of a level set](../../curvature-of-regular-level-sets/level-set-mean-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, §§1–3.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Progress in Mathematics 290, Birkhäuser, 2011, Ch. 1, §§1.1–1.5, Theorem 1.5.1.
