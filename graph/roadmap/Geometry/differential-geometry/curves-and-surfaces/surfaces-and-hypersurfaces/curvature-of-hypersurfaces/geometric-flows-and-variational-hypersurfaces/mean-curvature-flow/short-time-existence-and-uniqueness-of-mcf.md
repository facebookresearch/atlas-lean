# Short-time existence and uniqueness of MCF

This page is about the initial value problem for mean curvature flow. It asks whether a smooth compact immersed hypersurface without boundary in $\mathbb{R}^{n+1}$ can be evolved by mean curvature flow for some positive time, and whether its initial immersion determines that evolution.

Let $M^n$ be a smooth $n$-dimensional manifold ($n \ge 1$). For a smooth one-parameter family of immersions $F : M^n \times [0, T) \to \mathbb{R}^{n+1}$, $\partial_t F$ is its time derivative at fixed $p \in M^n$, and $g(t) = F(\cdot, t)^* g_{\mathrm{eucl}}$ is the induced Riemannian metric on $M^n$. $\Delta_{g(t)}$ is the analyst Laplace–Beltrami operator of $g(t)$, applied coordinatewise to $F$. $\mathbf{H}$ is the mean curvature vector of $F(\cdot, t)$, which equals $\Delta_{g(t)} F$. When $F(M^n, t)$ is two-sided with unit normal $\nu$ and second fundamental form $h(X, Y) = \langle D_X \nu, Y \rangle$, $\mathbf{H} = -H\nu$, where $H = \operatorname{tr}_{g(t)}(h)$ is the sum of the principal curvatures. A solution of $\partial_t F = \mathbf{H} = \Delta_{g(t)} F$ is a mean curvature flow in the sense of [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md).

**Theorem.** Short-time existence and uniqueness. If $M^n$ is compact without boundary and $F_0 : M^n \to \mathbb{R}^{n+1}$ is a smooth immersion, there exists $T > 0$ such that the PDE $\partial_t F = \mathbf{H} = \Delta_{g(t)} F$ with $F(\cdot, 0) = F_0$ has a unique smooth solution on $[0, T)$ (and as a geometric hypersurface evolution whose normal velocity equals $\mathbf{H}$, the flow is unique up to time-dependent reparametrization).

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Second fundamental form of a level set](../../level-set-second-fundamental-form.md)
- [Mean curvature of a level set](../../level-set-mean-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Mean curvature of a level set](../../level-set-mean-curvature.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, §1.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Progress in Mathematics 290, Birkhäuser, 2011, Ch. 1, Theorem 1.5.1.
