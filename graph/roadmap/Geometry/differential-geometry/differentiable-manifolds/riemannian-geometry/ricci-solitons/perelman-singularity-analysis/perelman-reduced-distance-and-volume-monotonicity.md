# Perelman's reduced distance and monotonicity of reduced volume

Along a backward Ricci flow, Perelman's $\mathcal{L}$-length defines a reduced distance $\ell(q, \bar\tau)$ whose Gaussian-weighted integral, the reduced volume $\tilde V(\bar\tau)$, is monotonically nonincreasing from $1$ and equals $1$ at a positive backward time if and only if the flow is flat Euclidean space.

Let $(M^n, g(t))$, $t \in [t_0 - T, t_0]$ ($T > 0$, $n \ge 2$), be a complete smooth solution of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ with uniformly bounded curvature (in particular, any smooth Ricci flow on a closed $n$-manifold). Fix a basepoint $p \in M$ and introduce backward time $\tau = t_0 - t \in [0, T]$.

For any piecewise smooth curve $\gamma : [0, \bar\tau] \to M$ ($0 < \bar\tau \le T$) with $\gamma(0) = p$ and $\gamma(\bar\tau) = q$, define the **$\mathcal{L}$-length**, **$\mathcal{L}$-distance**, **reduced distance**, and **reduced volume** by

$$\mathcal{L}(\gamma) = \int_0^{\bar\tau} \sqrt{\tau}\left(R\bigl(\gamma(\tau), t_0 - \tau\bigr) + |\dot\gamma(\tau)|_{g(t_0 - \tau)}^2\right) d\tau, \qquad L(q, \bar\tau) = \inf_{\gamma} \mathcal{L}(\gamma),$$

$$\ell(q, \bar\tau) = \frac{L(q, \bar\tau)}{2\sqrt{\bar\tau}}, \qquad \tilde V(\bar\tau) = \int_M (4\pi\bar\tau)^{-n/2} e^{-\ell(q, \bar\tau)}\,dV_{g(t_0 - \bar\tau)}(q).$$

Then:

1. (**Initial limit and monotonicity.**) $\lim_{\bar\tau \to 0^+} \tilde V(\bar\tau) = 1$, and $\tilde V(\bar\tau)$ is monotonically nonincreasing in $\bar\tau \in (0, T]$.
2. (**Euclidean rigidity.**) $\tilde V(\bar\tau) = 1$ for some $\bar\tau \in (0, T]$ if and only if $(M^n, g(t))$ is isometric to flat Euclidean space $(\mathbb{R}^n, g_{\mathrm{eucl}})$.
3. (**Differential inequality and noncollapsing.**) Away from the $\mathcal{L}$-cut locus, $\ell$ obeys Perelman's differential inequality $2\Delta \ell - |\nabla \ell|^2 + R + \frac{\ell - n}{\bar\tau} \le 0$ (and $\partial_{\bar\tau} \ell - \Delta \ell + |\nabla \ell|^2 - R + \frac{n}{2\bar\tau} \ge 0$ in the barrier/distributional sense), yielding Perelman's $\mathcal{L}$-geometry proof of $\kappa$-noncollapsing on all scales.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Scalar curvature and volume evolution along Ricci flow](../ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)

## Proof depends on

- [Scalar curvature and volume evolution along Ricci flow](../ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)
- [Second variation of energy and the Morse index form](../../sphere-theorem/comparison-geometry/second-variation-and-index-form.md)
- [Bishop–Gromov relative volume comparison theorem](../../riemannian-volume/volume-comparison/bishop-gromov-volume-comparison.md)

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §§17–26, Propositions 24.1 and 26.2.
- J. Morgan and G. Tian, [*Ricci Flow and the Poincaré Conjecture*](https://bookstore.ams.org/cmim-3), AMS Clay Mathematics Monographs 3, 2007, Ch. 7, §§7.1–7.4, Theorem 7.18 and Corollary 7.28.
