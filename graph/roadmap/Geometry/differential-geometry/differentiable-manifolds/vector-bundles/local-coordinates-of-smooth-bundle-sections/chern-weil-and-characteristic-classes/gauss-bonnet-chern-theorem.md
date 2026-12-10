# Generalized Gauss–Bonnet–Chern theorem

On any compact, oriented smooth Riemannian manifold $(M, g)$ of even dimension $2m$ without boundary, integrating the Pfaffian of the Levi-Civita curvature two-form $\frac{1}{2\pi}\Omega$ over $M$ yields the Euler characteristic $\chi(M)$.

Let $(M, g)$ be a compact, oriented smooth Riemannian manifold without boundary of even dimension $n = 2m \ge 2$, and let $\Omega$ be the curvature $2$-form of the Levi-Civita connection of $g$ in positively oriented local orthonormal frames. Then

$$\int_M \operatorname{Pf}\!\left(\frac{1}{2\pi}\Omega\right) = \chi(M),$$

where $\chi(M) = \sum_{k=0}^{2m} (-1)^k \dim H^k_{\mathrm{dR}}(M)$ is the Euler characteristic of $M$.

When $n = 2$ ($m = 1$), $\operatorname{Pf}(\frac{1}{2\pi}\Omega) = \frac{1}{2\pi} K\,dA$, recovering the classical Gauss–Bonnet formula $\int_M K\,dA = 2\pi\chi(M)$.

## Depends on

- [Euler class via the Pfaffian in Chern–Weil theory](euler-class-and-pfaffian.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [Euler class via the Pfaffian in Chern–Weil theory](euler-class-and-pfaffian.md)
- [Euler class as zero-section pullback of the Thom class](../../../differential-topology/thom-transversality-theorem/thom-isomorphism-and-cobordism/euler-class-as-zero-section-pullback.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Expansion

A complete expansion of Chern's intrinsic proof (1944) should establish:

1. Pulling back the Euler form $e(\nabla) = \operatorname{Pf}(\frac{1}{2\pi}\Omega)$ to the unit sphere bundle $\pi : S(TM) \to M$.
2. Constructing Chern's explicit transgression $(2m-1)$-form $\Pi$ on $S(TM)$ such that $\pi^* e(\nabla) = -d\Pi$ and the integral of $\Pi$ over each positively oriented unit sphere fiber $S^{2m-1}$ equals $+1$ (matching Bott–Tu's global angular form).
3. Choosing a smooth vector field $V$ on $M$ with finitely many isolated nondegenerate zeros $p_1, \dots, p_k$, applying Stokes' theorem on $M \setminus \bigcup_j B_\varepsilon(p_j)$ (whose inner sphere boundaries carry the reversed orientation), letting $\varepsilon \to 0$ to obtain $\int_M e(\nabla) = \sum_j \operatorname{ind}_{p_j}(V)$, and invoking the $2m$-dimensional Poincaré–Hopf theorem $\sum_j \operatorname{ind}_{p_j}(V) = \chi(M)$.

## Sources

- S.-S. Chern, [*A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian manifolds*](https://doi.org/10.2307/1969302), Ann. of Math. (2) 45 (1944), 747–752.
- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Appendix C.
- J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965 (reprinted Princeton University Press, 1997), §6 (Poincaré–Hopf index theorem).
