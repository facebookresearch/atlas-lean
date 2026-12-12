# Bochner–Weitzenböck identity

On a smooth Riemannian manifold $(M, g)$, the Laplacian of the squared gradient norm of a smooth function splits into the squared Hessian norm, a gradient-Laplacian pairing, and Ricci curvature; equivalently, on one-forms the Hodge Laplacian equals the connection Laplacian plus the Ricci operator.

Let $(M, g)$ be a smooth finite-dimensional Riemannian manifold without boundary, with Levi-Civita connection $\nabla$, covariant Hessian $\nabla^2 f$, and analyst Laplace–Beltrami operator $\Delta f = \operatorname{tr}_g(\nabla^2 f)$.

**Scalar Bochner formula.** For every $f \in C^3(M)$,

$$\frac{1}{2}\Delta(|\nabla f|^2) = |\nabla^2 f|^2 + \langle \nabla f, \nabla(\Delta f) \rangle + \operatorname{Ric}(\nabla f, \nabla f).$$

**Weitzenböck formula for one-forms.** For every smooth $1$-form $\omega \in \Omega^1(M)$ (note that $d^* = -\operatorname{div}$ is local and independent of orientation, agreeing with the global codifferential when $M$ is oriented), letting $\Delta_H = d d^* + d^* d$ denote the nonnegative Hodge Laplacian, $\nabla^* \nabla = -\operatorname{tr}_g(\nabla^2)$ the nonnegative rough (connection) Laplacian, and $\operatorname{Ric}^\sharp(\omega)$ the metric-dual Ricci endomorphism,

$$\Delta_H \omega = \nabla^* \nabla \omega + \operatorname{Ric}^\sharp(\omega),$$

and consequently

$$\frac{1}{2}\Delta(|\omega|^2) = |\nabla \omega|^2 - \langle \Delta_H \omega, \omega \rangle + \operatorname{Ric}(\omega^\sharp, \omega^\sharp).$$

## Depends on

- [Laplace–Beltrami operator](../laplacian.md)
- [Covariant Hessian](../../../riemannian-gradient-and-hessian/hessian.md)
- [Riemannian gradient](../../../riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Ricci curvature](../../../curvature-of-riemannian-manifolds/ricci.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../levi-civita-connection/levi-civita-exists-unique.md)
- [Riemann curvature endomorphism](../../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Ricci curvature](../../../curvature-of-riemannian-manifolds/ricci.md)
- [Laplace–Beltrami operator](../laplacian.md)

## Sources

- S. Bochner, [*Vector fields and Ricci curvature*](https://doi.org/10.1090/S0002-9904-1946-08647-4), Bull. Amer. Math. Soc. 52 (1946), 776–797.
- P. Petersen, [*Riemannian Geometry*](https://doi.org/10.1007/978-3-319-26654-1), 3rd ed., Springer GTM 171, 2016, Ch. 9, §9.1, Proposition 9.1.1 and Theorem 9.2.1.
