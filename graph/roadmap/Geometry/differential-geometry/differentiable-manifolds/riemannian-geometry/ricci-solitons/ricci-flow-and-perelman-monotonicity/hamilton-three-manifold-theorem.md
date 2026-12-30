# Hamilton's theorem on three-manifolds with positive Ricci curvature

Every compact connected three-dimensional smooth manifold admitting a Riemannian metric of strictly positive Ricci curvature also admits a Riemannian metric of constant positive sectional curvature, and is therefore diffeomorphic to a spherical space form $S^3 / \Gamma$.

Let $M$ be a compact, connected smooth $3$-dimensional manifold without boundary admitting a smooth Riemannian metric $g_0$ with $\operatorname{Ric}_{g_0} > 0$ everywhere on $M$. Then the normalized Ricci flow starting at $g_0$ exists for all time $\tilde t \in [0, \infty)$ and converges smoothly as $\tilde t \to \infty$ to a Riemannian metric $g_\infty$ on $M$ of constant positive sectional curvature.

Consequently, $M$ is diffeomorphic to a quotient $S^3 / \Gamma$ by a finite subgroup $\Gamma \subset \mathrm{SO}(4)$ acting freely on $S^3$.

## Depends on


- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](hamilton-deturck-short-time-existence.md)
- [Scalar curvature and volume evolution along Ricci flow](ricci-flow-curvature-evolution.md)
- [Hamilton's Ricci flow equation](ricci-flow-equation.md)

## Proof depends on


- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](hamilton-deturck-short-time-existence.md)
- [Scalar curvature and volume evolution along Ricci flow](ricci-flow-curvature-evolution.md)
- [Bonnet–Myers theorem](../../sphere-theorem/comparison-geometry/bonnet-myers-theorem.md)
- [Hamilton's tensor and invariant-cone maximum principles](../ricci-flow-curvature-and-kahler/hamilton-tensor-maximum-principle.md)
- [The Ricci tensor determines curvature in dimension three](three-dimensional-curvature-identity.md)
- [Preservation of a lower Ricci pinching bound in dimension three](preservation-of-lower-ricci-pinching.md)
- [Improved trace-free Ricci pinching in dimension three](three-dimensional-trace-free-ricci-pinching.md)
- [Scalar-curvature gradient estimate for positive-Ricci three-dimensional flow](positive-ricci-scalar-gradient-estimate.md)

## Expansion

1. Apply the tensor maximum principle to the symmetric tensor measuring the lower Ricci bound.
2. The three-dimensional curvature identity and preservation of $\operatorname{Ric}\ge\varepsilon Rg$ give the algebraic and preservation results. Hamilton works directly with the covariant Ricci tensor. Isolate the three-dimensional Ricci evolution and the ratio evolution used in that proof (Theorem 8.4 and Lemma 9.3). For a moving-frame presentation, derive the pinching evolution using the [Uhlenbeck moving-frame trick](../ricci-flow-curvature-and-kahler/uhlenbeck-trick-and-curvature-evolution.md) and check its null-eigenvector condition in that frame.
3. The trace-free Ricci estimate gives the power improvement $|\operatorname{Ric}-\tfrac13 Rg|^2\le C R^{2-\delta}$.
4. Starting from the scalar-gradient estimate, use the finite lifetime and curvature blow-up of the maximal unnormalized flow, together with Myers’s conjugate-point comparison along geodesics, to prove $R_{\max}/R_{\min}\to 1$ at the singular time (Lemma 11.11 and Theorems 14.1 and 15.1).
5. Establish all-time existence for the volume-normalized flow and uniform upper and positive lower scalar-curvature bounds (Section 16). Derive higher curvature-derivative bounds by Hamilton’s energy and interpolation estimates (Sections 12–14), then use the exponential decay of the normalized metric velocity and its spatial derivatives to obtain smooth exponential convergence to a metric of constant positive sectional curvature (Section 17).

## Sources

- R. S. Hamilton, [*Three-manifolds with positive Ricci curvature*](https://doi.org/10.4310/jdg/1214436922), J. Differential Geom. 17 (1982), 255–306, Main Theorem, p. 255.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS, 2004, Ch. 6.
