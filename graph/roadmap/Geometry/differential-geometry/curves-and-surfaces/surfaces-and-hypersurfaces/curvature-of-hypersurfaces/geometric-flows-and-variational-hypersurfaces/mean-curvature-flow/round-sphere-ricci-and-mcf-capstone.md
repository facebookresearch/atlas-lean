# Worked capstone: exact Ricci flow and mean curvature flow on the round n-sphere

On the round $n$-sphere $S^n(R_0)$ ($n \ge 2$, $R_0 > 0$), Ricci flow shrinks $R(t)^2 = R_0^2 - 2(n - 1)t$ to extinction at $T_{\mathrm{RF}} = \frac{R_0^2}{2(n - 1)}$ with $R_{\mathrm{scal}}(t) = \frac{n}{2(T_{\mathrm{RF}} - t)}$, while MCF gives $R(t)^2 = R_0^2 - 2nt$, $T_{\mathrm{MCF}} = \frac{R_0^2}{2n}$, and $|A|^2(T_{\mathrm{MCF}} - t) = \frac{1}{2}$.

Let $n \ge 2$, $R_0 > 0$, and let $S^n(R_0) = \{x \in \mathbb{R}^{n+1} : \|x\| = R_0\}$ carry the induced round metric $g_0 = R_0^2 g_{S^n(1)}$, where $g_{S^n(1)}$ is the unit round $n$-sphere metric satisfying $\operatorname{Ric}(g_{S^n(1)}) = (n - 1) g_{S^n(1)}$ and scalar curvature $R_{\mathrm{scal}}(g_{S^n(1)}) = n(n - 1)$.

1. (**Exact solution of Hamilton's Ricci flow.**) The maximal smooth solution of the Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ with $g(0) = g_0$ is $g(t) = R(t)^2 g_{S^n(1)}$ on $[0, T_{\mathrm{RF}})$, where

$$R(t)^2 = R_0^2 - 2(n - 1)t, \qquad T_{\mathrm{RF}} = \frac{R_0^2}{2(n - 1)},$$

and its scalar curvature is

$$R_{\mathrm{scal}}(t) = \frac{n(n - 1)}{R(t)^2} = \frac{n(n - 1)}{2(n - 1)(T_{\mathrm{RF}} - t)} = \frac{n}{2(T_{\mathrm{RF}} - t)} \qquad \text{for all } t \in [0, T_{\mathrm{RF}}).$$

2. (**Exact solution of mean curvature flow in $\mathbb{R}^{n+1}$.**) The maximal smooth mean curvature flow $\partial_t X = -H\nu$ (outward unit normal $\nu$, scalar mean curvature $H$) starting from $S^n(R_0)$ is the family of concentric spheres $X(p, t) = R(t)\omega(p)$, $\omega \in S^n(1)$, on $[0, T_{\mathrm{MCF}})$, where

$$R(t)^2 = R_0^2 - 2nt, \qquad T_{\mathrm{MCF}} = \frac{R_0^2}{2n},$$

and the squared norm of the second fundamental form is

$$|A|^2(t) = \frac{n}{R(t)^2} = \frac{n}{2n(T_{\mathrm{MCF}} - t)} = \frac{1}{2(T_{\mathrm{MCF}} - t)}, \qquad |A|^2(t)\,(T_{\mathrm{MCF}} - t) = \frac{1}{2}$$

for all $t \in [0, T_{\mathrm{MCF}})$.

## Depends on

- [Round Sphere Metric](../../../../../differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Hamilton's Ricci flow equation](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Scalar curvature and volume evolution along Ricci flow](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Mean curvature of the unit sphere](../../level-set-mean-curvature-sphere.md)
- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Type I and Type II singularities and self-shrinkers of MCF](mcf-singularity-types-and-self-shrinkers.md)

## Proof depends on

- [Round Sphere Metric](../../../../../differentiable-manifolds/riemannian-geometry/conformal-classes-of-riemannian-metrics/round-sphere-metric.md)
- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/hamilton-deturck-short-time-existence.md)
- [Scalar curvature and volume evolution along Ricci flow](../../../../../differentiable-manifolds/riemannian-geometry/ricci-solitons/ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Mean curvature of the unit sphere](../../level-set-mean-curvature-sphere.md)
- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Huisken's backward-heat-kernel monotonicity formula for MCF](huisken-monotonicity-formula.md)

## Sources

- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS Mathematical Surveys and Monographs 110, 2004, Ch. 1, §1.3, pp. 17–19.
- G. Huisken, [*Flow by mean curvature of convex surfaces into spheres*](https://doi.org/10.4310/jdg/1214438998), J. Differential Geom. 20 (1984), 237–266, §1.
- C. Mantegazza, [*Lecture Notes on Mean Curvature Flow*](https://doi.org/10.1007/978-3-0348-0145-4), Birkhäuser, 2011, Ch. 1, §1.2 and Ch. 3, §3.1.
