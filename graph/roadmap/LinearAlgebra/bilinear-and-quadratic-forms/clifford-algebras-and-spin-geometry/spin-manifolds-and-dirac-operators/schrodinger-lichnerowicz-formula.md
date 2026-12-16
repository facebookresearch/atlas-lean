# Schrödinger–Lichnerowicz formula for the spin Dirac operator

On a Riemannian spin manifold, the curvature term in the Bochner–Weitzenböck identity collapses purely to one quarter of the scalar curvature, yielding $D^2 = (\nabla^\Sigma)^* \nabla^\Sigma + \frac{1}{4} R_{\mathrm{scal}}$ (plus the twisting curvature Clifford action for twisted Dirac operators).

Let $(M, g)$ be an oriented $n$-dimensional Riemannian spin manifold ($n \ge 2$) with scalar curvature $R_{\mathrm{scal}}$ (so $R_{\mathrm{scal}} = n(n - 1)$ on the unit sphere $S^n$), complex spinor bundle $\Sigma M$ with Levi-Civita spin connection $\nabla^\Sigma$, and spin Dirac operator $D$.

**Theorem (Schrödinger 1932; Lichnerowicz 1963).**

1. **Untwisted spin Dirac operator:** On $\Gamma^\infty(M, \Sigma M)$,

$$
D^2 = (\nabla^\Sigma)^* \nabla^\Sigma + \frac{1}{4}\, R_{\mathrm{scal}}.
$$

2. **Twisted spin Dirac operator:** For any auxiliary Hermitian vector bundle $(E, \langle\cdot,\cdot\rangle_E, \nabla^E)$ with metric-compatible connection $\nabla^E$ and curvature $F^E \in \Omega^2(M, \operatorname{End}(E))$, the twisted Dirac operator $D_E$ on $\Sigma M \otimes E$ satisfies

$$
D_E^2 = \bigl(\nabla^{\Sigma \otimes E}\bigr)^* \nabla^{\Sigma \otimes E} + \frac{1}{4}\, R_{\mathrm{scal}} + \mathbf{c}(F^E),
$$

where the twisting curvature endomorphism is given in any local orthonormal frame $\{e_1, \dots, e_n\}$ by $\mathbf{c}(F^E)(\psi \otimes s) = \frac{1}{2}\sum_{i, j = 1}^n (e_i \cdot e_j \cdot \psi) \otimes F^E(e_i, e_j) s$.

## Depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Generalized Bochner–Weitzenböck identity for Dirac bundles](generalized-bochner-weitzenbock-for-dirac-bundles.md)
- [Scalar curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/scalar-curvature.md)

## Proof depends on

- [Generalized Bochner–Weitzenböck identity for Dirac bundles](generalized-bochner-weitzenbock-for-dirac-bundles.md)
- [Curvature endomorphism and Ricci contraction of the spin connection](spin-connection-curvature-formula.md)

## Sources

- E. Schrödinger, *Diracsches Elektron im Schwerefeld I*, Sitzungsberichte der Preussischen Akademie der Wissenschaften, Phys.-Math. Kl. (1932), 105–128.
- A. Lichnerowicz, *Spineurs harmoniques*, Comptes Rendus Acad. Sci. Paris 257 (1963), 7–9.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- N. Berline, E. Getzler, and M. Vergne, [*Heat Kernels and Dirac Operators*](https://doi.org/10.1007/978-3-642-58088-8), Springer, 1992, Ch. 3, §3.5 (p. 122).
