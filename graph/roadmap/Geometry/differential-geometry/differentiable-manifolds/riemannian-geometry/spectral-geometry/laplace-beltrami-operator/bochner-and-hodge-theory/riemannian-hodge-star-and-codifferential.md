# Riemannian Hodge star, codifferential, and Hodge Laplacian

On an oriented smooth $n$-dimensional Riemannian manifold $(M, g)$, the pointwise Hodge star $\star : \Omega^k(M) \to \Omega^{n-k}(M)$ defines the global $L^2$ inner product on forms, the formal adjoint codifferential $d^*$, and the nonnegative Hodge Laplacian $\Delta_H = d d^* + d^* d$.

Let $(M, g)$ be an oriented smooth $n$-dimensional Riemannian manifold without boundary with Riemannian volume form $dV_g \in \Omega^n(M)$ and induced pointwise inner product $\langle \cdot, \cdot \rangle_g$ on $\Lambda^k T^* M$.

**Hodge star.** For each $0 \le k \le n$, the **Hodge star** $\star : \Omega^k(M) \to \Omega^{n-k}(M)$ is the unique $C^\infty(M)$-linear isomorphism satisfying

$$\alpha \wedge \star\beta = \langle \alpha, \beta \rangle_g \, dV_g \qquad (\alpha, \beta \in \Omega^k(M)),$$

with $\star^2|_{\Omega^k} = (-1)^{k(n-k)}\operatorname{Id}$.

**Codifferential.** On $\Omega^k(M)$ ($1 \le k \le n$), the **codifferential** $d^* : \Omega^k(M) \to \Omega^{k-1}(M)$ is defined by $d^* = (-1)^{n(k+1)+1} \star d \star$ (and $d^* = 0$ on $\Omega^0(M)$). On compactly supported forms (or on closed $M$), $d^*$ is the formal $L^2$-adjoint of $d$:

$$\langle d\alpha, \beta \rangle_{L^2} = \langle \alpha, d^*\beta \rangle_{L^2}.$$

**Hodge Laplacian.** The **Hodge Laplacian** $\Delta_H : \Omega^k(M) \to \Omega^k(M)$ is defined by $\Delta_H = d d^* + d^* d$. On $0$-forms $f \in C^\infty(M)$, $\Delta_H f = d^* d f = -\Delta f$, where $\Delta = \operatorname{tr}_g(\nabla^2)$ is the analyst Laplace–Beltrami operator.

## Depends on

- [Hodge star characterization](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/hodge-star-operator/hodge-star-spec.md)
- [Laplace–Beltrami operator](../laplacian.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Hodge star characterization](../../../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/hodge-star-and-wedge-pairings/hodge-star-operator/hodge-star-spec.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.1–6.2, pp. 220–225.
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3.
