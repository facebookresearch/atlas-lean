# Evolution of metric, mean curvature, and second fundamental form along MCF

Along mean curvature flow in $\mathbb{R}^{n+1}$, the mean curvature and squared second fundamental form satisfy the reaction-diffusion equations $\partial_t H = \Delta H + |A|^2 H$ and $\partial_t |A|^2 = \Delta |A|^2 - 2|\nabla A|^2 + 2|A|^4$, preserving mean convexity and convexity and forcing finite-time extinction whenever $H > 0$.

Let $F : M^n \times [0, T) \to \mathbb{R}^{n+1}$ ($n \ge 1$) be a smooth two-sided solution of mean curvature flow $\partial_t F = -H\nu$ with induced metric $g_{ij}$, area element $d\mu$, unit normal $\nu$, second fundamental form $h_{ij}$, scalar mean curvature $H = g^{ij} h_{ij}$, and $|A|^2 = g^{ik} g^{jl} h_{ij} h_{kl}$.

1. (**Evolution equations.**) At every point of $M^n \times [0, T)$,

$$\frac{\partial g_{ij}}{\partial t} = -2 H h_{ij}, \qquad \frac{\partial}{\partial t}(d\mu) = -H^2\,d\mu, \qquad \frac{\partial \nu}{\partial t} = \nabla H,$$

$$\frac{\partial h_{ij}}{\partial t} = \Delta h_{ij} - 2 H h_{ik} g^{kl} h_{lj} + |A|^2 h_{ij},$$

$$\frac{\partial H}{\partial t} = \Delta H + |A|^2 H, \qquad \frac{\partial |A|^2}{\partial t} = \Delta |A|^2 - 2|\nabla A|^2 + 2|A|^4.$$

2. (**Maximum-principle consequences on compact hypersurfaces.**) Suppose $M^n$ is compact without boundary. Then:
   - (**Mean convexity and extinction bound.**) If $H_{\min}(0) = \min_{M} H(\cdot, 0) > 0$, then $H > 0$ is preserved and $H_{\min}(t) \ge \bigl(H_{\min}(0)^{-2} - \frac{2}{n} t\bigr)^{-1/2}$ whenever the radicand is positive, forcing maximal smooth existence time $T \le \frac{n}{2 H_{\min}(0)^2}$.
   - (**Preservation of convexity and pinching.**) By Hamilton's tensor maximum principle applied to $h_{ij} - \varepsilon H g_{ij}$, if $h_{ij} \ge \varepsilon H g_{ij} \ge 0$ at $t = 0$ for some $\varepsilon \in [0, 1/n]$, then $h_{ij} \ge \varepsilon H g_{ij} \ge 0$ persists for all $t \in [0, T)$.
   - (**Avoidance principle.**) Two compact smooth hypersurfaces moving by MCF that are initially disjoint remain disjoint throughout their common smooth existence interval, with nondecreasing Euclidean distance between them.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [First and second variation of hypersurface area and the Jacobi operator](first-and-second-variation-of-hypersurface-area.md)
- [Hamilton's tensor and invariant-cone maximum principles](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-curvature-and-kahler/hamilton-tensor-maximum-principle.md)

## Proof depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [First and second variation of hypersurface area and the Jacobi operator](first-and-second-variation-of-hypersurface-area.md)
- [Hamilton's tensor and invariant-cone maximum principles](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-curvature-and-kahler/hamilton-tensor-maximum-principle.md)
- [Laplace–Beltrami operator](../../../../../differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Sources

- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, §§3–4, Lemmas 3.2–3.5 and Theorem 4.3.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Birkhäuser, 2011, Ch. 2, §§2.2–2.4, Propositions 2.3.1–2.3.6 and Theorem 2.2.1.
