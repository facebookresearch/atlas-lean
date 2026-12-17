# Hodge isomorphism theorem

On a closed oriented Riemannian manifold $(M, g)$, every de Rham cohomology class contains a unique harmonic representative, giving a canonical vector-space isomorphism $\mathcal{H}^k(M) \cong H^k_{\mathrm{dR}}(M)$ and an analytical proof of Poincaré duality via the Hodge star.

Let $(M, g)$ be a compact, oriented smooth $n$-dimensional Riemannian manifold without boundary, and let $0 \le k \le n$.

**Unique harmonic representative.** Every closed $k$-form $\omega \in \Omega^k(M)$ ($d\omega = 0$) has a unique decomposition $\omega = h + d\eta$ with $h \in \mathcal{H}^k(M)$ and $d\eta \in d\Omega^{k-1}(M)$. Hence the map $\omega \mapsto [\omega]$ restricts to a linear isomorphism

$$\mathcal{H}^k(M) \xrightarrow{\;\sim\;} H^k_{\mathrm{dR}}(M).$$

**Finite Betti numbers and Hodge-star Poincaré duality.** In particular, every Betti number $b_k(M) = \dim_{\mathbb{R}} H^k_{\mathrm{dR}}(M)$ is finite, and since $\star$ commutes with $\Delta_H$ it restricts to an isomorphism $\star : \mathcal{H}^k(M) \xrightarrow{\sim} \mathcal{H}^{n-k}(M)$, yielding $b_k(M) = b_{n-k}(M)$ and nondegeneracy of the wedge-integration pairing $(\alpha, \beta) \mapsto \int_M \alpha \wedge \beta$.

## Depends on

- [Hodge decomposition theorem](hodge-decomposition-theorem.md)
- [Wedge duality from a finite smooth cover](../../../../differential-forms-and-integration/compactly-supported-forms-and-duality/finite-cover-wedge-duality.md)

## Proof depends on

- [Hodge decomposition theorem](hodge-decomposition-theorem.md)
- [Riemannian Hodge star, codifferential, and Hodge Laplacian](riemannian-hodge-star-and-codifferential.md)

## Sources

- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6, §6.2, Theorem 6.11 and Corollaries, pp. 224–226.
- J. Jost, [*Riemannian Geometry and Geometric Analysis*](https://doi.org/10.1007/978-3-319-61860-9), 7th ed., Springer, 2017, Ch. 3, §3.3, Theorem 3.3.2.
