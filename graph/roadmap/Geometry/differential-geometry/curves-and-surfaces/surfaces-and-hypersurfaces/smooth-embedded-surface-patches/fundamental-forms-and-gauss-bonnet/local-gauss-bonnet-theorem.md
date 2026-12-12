# Local Gauss–Bonnet theorem

On a simple coordinate region $R$ of an oriented smooth embedded surface bounded by a positively oriented piecewise-smooth Jordan curve $\partial R$, the integral of Gaussian curvature over $R$ plus the boundary integral of geodesic curvature and the sum of exterior vertex turning angles $\sum \delta_i$ equals $2\pi$.

Let $S \subset \mathbb{R}^3$ be an oriented smooth embedded surface, and let $R \subset S$ be a compact region contained in a single positively oriented orthogonal coordinate patch $X : U \to S$ ($U \subseteq \mathbb{R}^2$ open) such that $R$ is homeomorphic to a closed disk and its boundary $\partial R$ is a positively oriented simple closed piecewise-smooth regular curve consisting of finitely many unit-speed arcs $\gamma_1, \dots, \gamma_m$. At each vertex $i$, let $w_i^-$ and $w_i^+$ be the incoming and outgoing unit tangents, assuming no reversal ($w_i^+ \ne -w_i^-$).

Let $\delta_i \in (-\pi, \pi)$ denote the signed exterior turning angle at vertex $i$ (equal to $\pi - \beta_i$ for interior angle $\beta_i \in (0, 2\pi)$). Then

$$\iint_R K\,dA + \sum_{i=1}^m \int_{\gamma_i} k_g(s)\,ds + \sum_{i=1}^m \delta_i = 2\pi.$$

For a geodesic triangle ($k_g \equiv 0$ on all three sides) with interior angles $\alpha, \beta, \gamma \in (0, \pi)$, this specializes to the angle-excess formula $\iint_R K\,dA = (\alpha + \beta + \gamma) - \pi$.

## Depends on

- [Second fundamental form, shape operator, and curvatures of a surface](second-fundamental-form-and-gauss-map.md)
- [Theorema Egregium](theorema-egregium.md)
- [Total signed geodesic curvature with corners](../../turning-and-parallel-transport/total-signed-geodesic-curvature.md)

## Proof depends on

- [Theorema Egregium](theorema-egregium.md)
- [Total signed geodesic curvature with corners](../../turning-and-parallel-transport/total-signed-geodesic-curvature.md)
- [Parallel transport around a loop with corners](../../turning-and-parallel-transport/parallel-field-around-a-loop.md)
- [Hopf's Umlaufsatz](../../../plane-and-space-curves/hopf-s-umlaufsatz/hopf-umlaufsatz.md)

## Sources

- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §4-5, Local Gauss–Bonnet Theorem, pp. 264–268.
- B. O'Neill, [*Elementary Differential Geometry*](https://doi.org/10.1016/C2009-0-05241-6), rev. 2nd ed., Academic Press, 2006, Ch. 6, §6.6, Theorem 6.3.
