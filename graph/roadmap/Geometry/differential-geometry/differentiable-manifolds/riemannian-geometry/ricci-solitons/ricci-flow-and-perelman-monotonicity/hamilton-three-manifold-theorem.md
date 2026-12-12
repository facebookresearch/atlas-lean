# Hamilton's theorem on three-manifolds with positive Ricci curvature

Every compact connected three-dimensional smooth manifold admitting a Riemannian metric of strictly positive Ricci curvature also admits a Riemannian metric of constant positive sectional curvature, and is therefore diffeomorphic to a spherical space form $S^3 / \Gamma$.

Let $M$ be a compact, connected smooth $3$-dimensional manifold without boundary admitting a smooth Riemannian metric $g_0$ with $\operatorname{Ric}_{g_0} > 0$ everywhere on $M$. Then the normalized Ricci flow starting at $g_0$ exists for all time $\tilde t \in [0, \infty)$ and converges smoothly as $\tilde t \to \infty$ to a Riemannian metric $g_\infty$ on $M$ of constant positive sectional curvature.

Consequently, $M$ is diffeomorphic to a quotient $S^3 / \Gamma$ by a finite subgroup $\Gamma \subset \mathrm{SO}(4)$ acting freely on $S^3$.

## Depends on

- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](hamilton-deturck-short-time-existence.md)
- [Scalar curvature and volume evolution along Ricci flow](ricci-flow-curvature-evolution.md)

## Proof depends on

- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](hamilton-deturck-short-time-existence.md)
- [Scalar curvature and volume evolution along Ricci flow](ricci-flow-curvature-evolution.md)
- [Bonnet–Myers theorem](../../sphere-theorem/comparison-geometry/bonnet-myers-theorem.md)

## Expansion

A complete expansion should decompose Hamilton's 1982 proof into:

1. Hamilton's tensor maximum principle for symmetric $2$-tensors evolving by $\partial_t M = \Delta M + \Phi(M)$ under null-eigenvector conditions.
2. Preservation of $\operatorname{Ric} \ge \varepsilon R g$ in dimension $3$ via the Uhlenbeck trick and the three-dimensional algebraic identity expressing $\operatorname{Rm}$ in terms of $\operatorname{Ric}$ and $g$.
3. Pinching improvement: $|\operatorname{Ric} - \frac{1}{3} R g|^2 \le C R^{2 - \delta}$ for some $\delta > 0$.
4. Gradient estimate for scalar curvature ($|\nabla R|$ controlled by $R$), yielding uniform curvature comparability $R_{\max}/R_{\min} \to 1$ as the singular time is approached.
5. Shi-type derivative bounds and smooth exponential convergence of the normalized flow to a constant-curvature metric.

## Sources

- R. S. Hamilton, [*Three-manifolds with positive Ricci curvature*](https://doi.org/10.4310/jdg/1214436922), J. Differential Geom. 17 (1982), 255–306, Main Theorem, p. 255.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS, 2004, Ch. 6.
