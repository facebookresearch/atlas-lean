# Scalar curvature and volume evolution along Ricci flow

Along Hamilton's Ricci flow on a closed manifold, the scalar curvature evolves by the reaction-diffusion equation $\partial_t R = \Delta R + 2|\operatorname{Ric}|^2$, which forces any lower bound on $R$ to be preserved and yields finite-time blow-up whenever $R(0) > 0$.

Let $(M, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ on a compact $n$-dimensional manifold $M$ ($n \ge 2$), with analyst Laplace–Beltrami operator $\Delta_{g(t)} = \operatorname{tr}_{g(t)}(\nabla^2)$. Then:

**Scalar curvature evolution.**

$$\frac{\partial R}{\partial t} = \Delta_{g(t)} R + 2 |\operatorname{Ric}|_{g(t)}^2 \ge \Delta_{g(t)} R + \frac{2}{n} R^2.$$

**Volume element evolution.** $\partial_t (dV_{g(t)}) = -R\,dV_{g(t)}$.

**Scalar curvature minimum principle.** Letting $R_{\min}(t) = \min_{x \in M} R(x, t)$, if $R_{\min}(0) \ge \rho$ for a constant $\rho \in \mathbb{R}$, then $R_{\min}(t) \ge \rho / (1 - \frac{2\rho}{n} t)$ for all $t \in [0, T)$ with $1 - \frac{2\rho}{n} t > 0$. In particular, $R \ge 0$ is preserved, and if $R_{\min}(0) = \rho > 0$ then the maximal smooth existence time satisfies $T \le n / (2\rho)$.

## Depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Sources

- R. S. Hamilton, [*Three-manifolds with positive Ricci curvature*](https://doi.org/10.4310/jdg/1214436922), J. Differential Geom. 17 (1982), 255–306, §7, Lemma 7.1 and Corollary 7.2.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS, 2004, Ch. 2, §2.5, Lemma 2.38 and Corollary 2.40.
