# Mean curvature flow of hypersurfaces

This page defines mean curvature flow. This geometric evolution moves a smooth immersed hypersurface of $\mathbb{R}^{n+1}$ in its normal direction, with velocity equal to its mean curvature vector. The page also records the flow's scalar normal form.

Let $M^n$ be a smooth $n$-dimensional manifold without boundary ($n \ge 1$) and let $I \subseteq \mathbb{R}$ be an interval.

**Definition.** A smooth one-parameter family of immersions $F : M^n \times I \to \mathbb{R}^{n+1}$ is a solution of **mean curvature flow (MCF)** if

$$\frac{\partial F}{\partial t}(p, t) = \mathbf{H}(p, t) = \Delta_{g(t)} F(p, t) \qquad \text{for all } (p, t) \in M^n \times I,$$

where $g(t) = F(\cdot, t)^* g_{\mathrm{eucl}}$ is the induced Riemannian metric on $M^n$, $\Delta_{g(t)}$ is its analyst Laplace–Beltrami operator applied coordinatewise, and $\mathbf{H}$ is the mean curvature vector.

When $M_t = F(M^n, t)$ is two-sided with chosen unit normal $\nu$ (outward for a closed embedded hypersurface) and second fundamental form $h(X, Y) = \langle D_X \nu, Y \rangle$, the scalar mean curvature is the sum of principal curvatures $H = \operatorname{tr}_{g(t)}(h) = \sum_{i=1}^n \kappa_i$ (so $H = n/R$ on the round sphere $S^n(R)$), $\mathbf{H} = -H\nu$ is invariant under reversing $\nu$, and the flow reads

$$\frac{\partial F}{\partial t} = -H \nu.$$

## Depends on

- [Second fundamental form of a level set](../../level-set-second-fundamental-form.md)
- [Mean curvature of a level set](../../level-set-mean-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Mean curvature of a level set](../../level-set-mean-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, §1.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Progress in Mathematics 290, Birkhäuser, 2011, Ch. 1, §1.1.
