# Huisken's convergence theorem for convex hypersurfaces under MCF

Every compact, smoothly embedded, uniformly convex hypersurface $M_0^n \subset \mathbb{R}^{n+1}$ ($n \ge 2$) evolving by mean curvature flow remains strictly convex, shrinks to a single round point in finite time $T < \infty$, and after area-preserving rescaling converges smoothly to a round $n$-sphere.

Let $n \ge 2$ and let $F_0 : M^n \to \mathbb{R}^{n+1}$ be a smooth immersion of a compact, connected $n$-manifold without boundary whose second fundamental form is strictly positive definite everywhere ($h_{ij} > 0$ with respect to the outward unit normal, so $F_0$ embeds $M^n$ as the boundary of a strictly convex body in $\mathbb{R}^{n+1}$). Then the unique maximal smooth mean curvature flow $F : M^n \times [0, T) \to \mathbb{R}^{n+1}$ starting at $F_0$ satisfies:

1. (**Finite extinction to a point.**) $T < \infty$, $M_t = F(M^n, t)$ remains smoothly embedded and strictly convex for all $t \in [0, T)$, and there exists a unique point $x_0 \in \mathbb{R}^{n+1}$ such that $M_t$ converges in Hausdorff distance to $\{x_0\}$ as $t \to T^-$ (with $\operatorname{Area}(M_t) \to 0$ and $\operatorname{Vol}(\Omega_t) \to 0$).
2. (**Asymptotic roundness.**) The area-preserving rescaled hypersurfaces

$$\tilde M_t = \left(\frac{\operatorname{Area}(M_0)}{\operatorname{Area}(M_t)}\right)^{1/n} (M_t - x_0)$$

converge smoothly in $C^\infty$ as $t \to T^-$ to a round $n$-sphere centered at the origin of area $\operatorname{Area}(M_0)$.

In dimension $n = 1$, the Gage–Hamilton theorem (1986) establishes the analogous convergence for convex closed plane curves, and Grayson's theorem (1987) removes the convexity hypothesis for every smoothly embedded closed plane curve.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Hamilton's tensor and invariant-cone maximum principles](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-curvature-and-kahler/hamilton-tensor-maximum-principle.md)
- [Convex sets](../../../../../../convex-geometry/convex-set.md)

## Proof depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Hamilton's tensor and invariant-cone maximum principles](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-curvature-and-kahler/hamilton-tensor-maximum-principle.md)

## Expansion

A complete expansion should decompose Huisken's 1984 proof into:

1. Preservation of strict pinching $h_{ij} \ge \varepsilon H g_{ij}$ via Hamilton's tensor maximum principle.
2. Huisken's integral pinching estimate: controlling $f_\sigma = |A^\circ|^2 H^{\sigma - 2}$ (where $A^\circ = A - \frac{1}{n} H g$ is the traceless second fundamental form) in $L^p$ via the Michael–Simon Sobolev inequality and Stampacchia iteration to obtain $|A^\circ|^2 \le C H^{2 - \sigma}$ for some $\sigma > 0$.
3. Gradient estimate $|\nabla H|^2 \le \eta H^4 + C(\eta)$ and Bonnet–Myers diameter comparison on $(M_t, g(t))$ yielding $H_{\max}(t)/H_{\min}(t) \to 1$ as $t \to T^-$.
4. Higher derivative bounds on $|\nabla^m A|^2$ and smooth exponential convergence of the area-preserving rescaled flow $\tilde M_t$ to a round $n$-sphere.

## Sources

- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, Theorem 1.1.
- M. Gage and R. S. Hamilton, [*The heat equation shrinking convex plane curves*](https://doi.org/10.4310/jdg/1214439902), J. Differential Geom. 23 (1986), 69–96, Main Theorem.
- M. A. Grayson, [*The heat equation shrinks embedded plane curves to round points*](https://doi.org/10.4310/jdg/1214441371), J. Differential Geom. 26 (1987), 285–314, Main Theorem.
