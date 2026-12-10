# Lichnerowicz–Weitzenböck formula and Â-genus obstruction to positive scalar curvature

On a Riemannian spin manifold, the square of the Atiyah–Singer Dirac operator splits as $D^2 = \nabla^*\nabla + \frac{1}{4} R_g$, forcing harmonic spinors to vanish whenever $R_g \ge 0$ and $R_g \not\equiv 0$; consequently, no closed spin $4k$-manifold with nonzero $\hat A$-genus admits a metric of positive scalar curvature.

Let $(M^n, g)$ ($n \ge 2$) be a smooth Riemannian spin manifold without boundary, with complex spinor bundle $S(M)$, Levi-Civita spin connection $\nabla$, nonnegative rough connection Laplacian $\nabla^*\nabla = -\operatorname{tr}_g(\nabla^2)$, and Atiyah–Singer Dirac operator $D\psi = \sum_{i=1}^n e_i \cdot \nabla_{e_i}\psi$ in a local $g$-orthonormal frame $\{e_i\}$.

1. (**Schrödinger–Lichnerowicz–Weitzenböck formula.**) For every smooth spinor section $\psi \in \Gamma(S(M))$,

$$D^2 \psi = \nabla^*\nabla \psi + \frac{1}{4} R_g\,\psi,$$

where $R_g$ is the scalar curvature of $(M^n, g)$.

2. (**Harmonic spinor vanishing.**) Suppose $M^n$ is compact without boundary and $R_g \ge 0$ everywhere on $M^n$. Integrating $\langle D^2\psi, \psi \rangle$ over $M^n$ gives

$$\int_M |D\psi|^2\,dV_g = \int_M \left(|\nabla\psi|^2 + \frac{1}{4} R_g |\psi|^2\right) dV_g,$$

so every harmonic spinor ($D\psi = 0$) is parallel ($\nabla\psi \equiv 0$). If $R_g(x_0) > 0$ at some point $x_0 \in M^n$, then $\ker D = \{0\}$.

3. (**Lichnerowicz's $\hat A$-genus obstruction.**) If $M^{4k}$ ($k \ge 1$) is a closed spin $4k$-manifold with $\hat A(M) \ne 0$ (where $\hat A(M) = \int_M \hat{\mathbf{A}}(p_1(TM), \dots, p_k(TM)) = \operatorname{ind}(D^+)$ by the Atiyah–Singer index theorem), then $M^{4k}$ admits no Riemannian metric of strictly positive scalar curvature, and every metric on $M^{4k}$ with $R_g \ge 0$ satisfies $R_g \equiv 0$ and admits a nontrivial parallel spinor (hence is Ricci-flat).

## Depends on

- [Bochner–Weitzenböck identity](../bochner-and-hodge-theory/bochner-weitzenbock-identity.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Manifolds admitting a metric of positive scalar curvature](../../../curvature-of-riemannian-manifolds/admits-positive-scalar-curvature-metric.md)
- [Pontryagin classes via Chern–Weil theory](../../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/pontryagin-classes-via-chern-weil.md)

## Proof depends on

- [Bochner–Weitzenböck identity](../bochner-and-hodge-theory/bochner-weitzenbock-identity.md)
- [Riemann curvature endomorphism](../../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)
- [Pontryagin classes via Chern–Weil theory](../../../../vector-bundles/local-coordinates-of-smooth-bundle-sections/chern-weil-and-characteristic-classes/pontryagin-classes-via-chern-weil.md)

## Sources

- A. Lichnerowicz, *Spineurs harmoniques*, C. R. Acad. Sci. Paris 257 (1963), 7–9.
- H. B. Lawson Jr. and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton Mathematical Series 38, Princeton University Press, 1989, Ch. II, §8, Theorem 8.8 and Corollary 8.9, pp. 160–162.
