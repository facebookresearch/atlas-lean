# Harmonic forms and elliptic regularity of the Hodge Laplacian

On a closed oriented Riemannian manifold, the Hodge Laplacian $\Delta_H$ is a formally self-adjoint elliptic second-order operator whose kernel $\mathcal{H}^k(M) = \ker d \cap \ker d^*$ consists of smooth harmonic $k$-forms and has finite dimension.

Let $(M, g)$ be a compact, oriented smooth $n$-dimensional Riemannian manifold without boundary, and fix $0 \le k \le n$. A $k$-form $\omega \in \Omega^k(M)$ is **harmonic** if $\Delta_H \omega = 0$; write $\mathcal{H}^k(M) = \ker(\Delta_H : \Omega^k(M) \to \Omega^k(M))$.

**Closed and coclosed characterization.** For every $\omega \in \Omega^k(M)$, integration by parts gives

$$\langle \Delta_H \omega, \omega \rangle_{L^2} = \|d\omega\|_{L^2}^2 + \|d^*\omega\|_{L^2}^2,$$

so $\Delta_H \omega = 0$ if and only if $d\omega = 0$ and $d^*\omega = 0$.

**Ellipticity and regularity.** Under the Fourier convention $\sigma(\partial_j) = i\xi_j$, the principal symbol of $\Delta_H$ at $(x, \xi) \in T^*M \setminus \{0\}$ is $\sigma(\Delta_H)(x, \xi) = |\xi|_g^2 \operatorname{Id}$, which is invertible for all $\xi \ne 0$; hence $\Delta_H$ is elliptic, and every distributional solution $\omega$ of $\Delta_H \omega = \eta$ with $\eta \in \Omega^k(M)$ is smooth.

**Finite-dimensionality and Fredholm solvability.** $\dim_{\mathbb{R}} \mathcal{H}^k(M) < \infty$, and the equation $\Delta_H \alpha = \beta$ ($\beta \in \Omega^k(M)$) admits a smooth solution $\alpha \in \Omega^k(M)$ if and only if $\beta$ is $L^2$-orthogonal to $\mathcal{H}^k(M)$.

## Depends on

- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Proof depends on

- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Expansion

A complete expansion should provide Sobolev spaces $H^s(\Lambda^k T^*M)$ on closed manifolds, Gårding's elliptic inequality for $\Delta_H$, the Rellich compact embedding theorem, Weyl's elliptic regularity lemma, and the Fredholm alternative for self-adjoint elliptic operators.

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §§6.4–6.5, Theorem 6.11 and Theorem 6.31, pp. 224–253.
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.1.
