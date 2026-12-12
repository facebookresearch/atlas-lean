# Perelman's F- and W-entropy functionals and monotonicity formulas

Along Hamilton's Ricci flow on a closed manifold coupled with the backward conjugate heat equation, Perelman's $\mathcal{F}$-functional and scale-invariant $\mathcal{W}$-entropy functional are monotonically nondecreasing, with equality characterized by steady and shrinking gradient Ricci solitons.

Let $(M, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ on a closed $n$-dimensional manifold $M$ ($n \ge 2$).

**$\mathcal{F}$-functional monotonicity.** Define $\mathcal{F}(g, f) = \int_M (R + |\nabla f|^2) e^{-f}\,dV_g$. If $f(t)$ solves the backward equation $\partial_t f = -\Delta f + |\nabla f|^2 - R$ (preserving $\int_M e^{-f}\,dV_g$), then

$$\frac{d}{dt}\mathcal{F}(g(t), f(t)) = 2 \int_M \left|\operatorname{Ric}(g(t)) + \nabla^2 f(t)\right|^2 e^{-f(t)}\,dV_{g(t)} \ge 0,$$

with time derivative identically zero if and only if $\operatorname{Ric}(g(t)) + \nabla^2 f(t) = 0$ (a steady gradient Ricci soliton).

**$\mathcal{W}$-entropy monotonicity.** For $\tau(t) > 0$ satisfying $\partial_t \tau = -1$ and $f(t)$ solving the conjugate heat equation $\partial_t f = -\Delta f + |\nabla f|^2 - R + \frac{n}{2\tau}$ with $\int_M (4\pi\tau)^{-n/2} e^{-f}\,dV_g = 1$, define

$$\mathcal{W}(g, f, \tau) = \int_M \left[\tau\left(R + |\nabla f|^2\right) + f - n\right] (4\pi\tau)^{-n/2} e^{-f}\,dV_g.$$

Then

$$\frac{d}{dt}\mathcal{W}(g(t), f(t), \tau(t)) = 2\tau(t) \int_M \left|\operatorname{Ric}(g(t)) + \nabla^2 f(t) - \frac{1}{2\tau(t)} g(t)\right|^2 (4\pi\tau(t))^{-n/2} e^{-f(t)}\,dV_{g(t)} \ge 0,$$

with zero time derivative if and only if $(M, g(t), f(t))$ is a gradient shrinking Ricci soliton with constant $c = 1/(2\tau(t))$.

## Depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Scalar curvature and volume evolution along Ricci flow](ricci-flow-curvature-evolution.md)
- [Gradient shrinking Ricci soliton](../is-gradient-shrinking-ricci-soliton.md)
- [Covariant Hessian](../../riemannian-gradient-and-hessian/hessian.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Scalar curvature and volume evolution along Ricci flow](ricci-flow-curvature-evolution.md)
- [Bochner–Weitzenböck identity](../../spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/bochner-weitzenbock-identity.md)
- [Gradient shrinking Ricci soliton](../is-gradient-shrinking-ricci-soliton.md)

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §§5–11.
- J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, AMS Clay Mathematics Monographs 3, 2007, Chs. 5–6.
