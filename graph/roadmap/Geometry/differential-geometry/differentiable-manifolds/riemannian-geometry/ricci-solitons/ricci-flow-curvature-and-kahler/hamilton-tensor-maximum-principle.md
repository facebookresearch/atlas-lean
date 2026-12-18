# Hamilton's tensor and invariant-cone maximum principles

Along a parabolic reaction-diffusion system on a compact manifold, nonnegativity of a symmetric $2$-tensor is preserved whenever the reaction term satisfies Hamilton's null-eigenvector condition, and more generally any closed, fiberwise convex, parallel-invariant set preserved by the fiberwise ODE is preserved by the PDE.

Let $M$ be a compact smooth $n$-dimensional manifold without boundary ($n \ge 1$), and let $g(t)$, $t \in [0, T)$, be a smooth one-parameter family of Riemannian metrics on $M$ with analyst rough Laplacian $\Delta_{g(t)} = \operatorname{tr}_{g(t)}(\nabla^{g(t)2})$.

1. (**Symmetric $2$-tensor maximum principle.**) Let $S(t)$ be a smooth time-dependent symmetric $(0, 2)$-tensor on $M$ solving

$$\frac{\partial S}{\partial t} = \Delta_{g(t)} S + \nabla_{u(t)} S + N(S, g(t)),$$

where $u(t)$ is a smooth time-dependent vector field and $N(S, g)$ is a smooth symmetric $(0, 2)$-tensor constructed algebraically from $S$ and $g$ (locally Lipschitz in $S$). Assume $N$ satisfies the **null-eigenvector condition**: whenever a symmetric $(0, 2)$-tensor $S$ at $x \in M$ is positive semidefinite ($S \ge 0$) and $v \in T_x M$ satisfies $S(v, \cdot) = 0$, one has $N(S, g)(v, v) \ge 0$. If $S(0) \ge 0$ everywhere on $M$, then $S(t) \ge 0$ everywhere on $M$ for all $t \in [0, T)$.

2. (**Vector-bundle ODE–PDE maximum principle.**) Let $(E, h) \to M$ be a smooth real vector bundle with time-independent fiber metric $h$ and smooth time-dependent $h$-compatible connections $D(t)$, and let $K \subset E$ be a closed subset whose fibers $K_x \subset E_x$ are convex, nonempty, and invariant under parallel transport by $D(t)$ for every $t \in [0, T)$. Suppose a smooth fiberwise vector field $\Phi : E \times [0, T) \to E$ (locally Lipschitz in the fiber variable) preserves $K$ under the fiberwise ordinary differential equation $\frac{ds}{dt} = \Phi(s, t)$. Then every smooth section $s(t) \in \Gamma(E)$ solving

$$\frac{\partial s}{\partial t} = \Delta_{D(t)} s + D_{u(t)} s + \Phi(s, t)$$

with $s(x, 0) \in K_x$ for all $x \in M$ satisfies $s(x, t) \in K_x$ for all $(x, t) \in M \times [0, T)$.

## Depends on

- [Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow](uhlenbeck-trick-and-curvature-evolution.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Convex sets](../../../../../convex-geometry/convex-set.md)

## Proof depends on

- [Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow](uhlenbeck-trick-and-curvature-evolution.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Convex sets](../../../../../convex-geometry/convex-set.md)

## Sources

- R. S. Hamilton, [*Three-manifolds with positive Ricci curvature*](https://doi.org/10.4310/jdg/1214436922), J. Differential Geom. 17 (1982), 255–306, §9, Theorem 9.1.
- R. S. Hamilton, [*Four-manifolds with positive curvature operator*](https://doi.org/10.4310/jdg/1214440433), J. Differential Geom. 24 (1986), 153–179, §4, Theorem 4.3.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS Mathematical Surveys and Monographs 110, 2004, Ch. 4, §§4.2–4.3, Theorems 4.6 and 4.13.
