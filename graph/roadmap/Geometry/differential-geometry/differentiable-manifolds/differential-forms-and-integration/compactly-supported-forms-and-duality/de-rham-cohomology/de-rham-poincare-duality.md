# Poincaré duality in de Rham cohomology

For any oriented smooth $n$-manifold $M$ admitting a finite good cover (in particular, any closed oriented smooth $n$-manifold), the wedge-integration pairing $([\alpha], [\beta]) \mapsto \int_M \alpha \wedge \beta$ identifies $H^k_{\mathrm{dR}}(M)$ with the dual space of $H^{n-k}_{c,\mathrm{dR}}(M)$ for every $0 \le k \le n$.

Let $M$ be an oriented, Hausdorff, second-countable smooth $n$-manifold without boundary ($n \ge 0$) admitting a finite good open cover. For each $0 \le k \le n$, define the bilinear pairing $P_M^k$ on $H^k_{\mathrm{dR}}(M) \times H^{n-k}_{c,\mathrm{dR}}(M)$ into $\mathbb{R}$ by

$$P_M^k([\alpha], [\beta]) = \int_M \alpha \wedge \beta.$$

Then:

1. $P_M^k$ is well-defined by Stokes' theorem on boundaryless manifolds and induces a linear isomorphism between $H^k_{\mathrm{dR}}(M)$ and $(H^{n-k}_{c,\mathrm{dR}}(M))^*$, with both spaces finite-dimensional.
2. When $M$ is compact, $H^{n-k}_{c,\mathrm{dR}}(M) = H^{n-k}_{\mathrm{dR}}(M)$, so the pairing on $H^k_{\mathrm{dR}}(M) \times H^{n-k}_{\mathrm{dR}}(M)$ is nondegenerate, $\dim H^k_{\mathrm{dR}}(M) = \dim H^{n-k}_{\mathrm{dR}}(M)$, and the Euler characteristic $\chi(M) = \sum_{k=0}^n (-1)^k \dim H^k_{\mathrm{dR}}(M)$ vanishes whenever $n$ is odd.

## Depends on

- [De Rham complex and de Rham cohomology](de-rham-complex-and-cohomology.md)
- [Integral of a compactly supported top form](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)
- [Wedge duality from a finite smooth cover](../finite-cover-wedge-duality.md)

## Proof depends on

- [Wedge duality from a finite smooth cover](../finite-cover-wedge-duality.md)
- [Mayer–Vietoris sequences for de Rham cohomology](mayer-vietoris-for-de-rham-cohomology.md)
- [Poincaré lemma for de Rham cohomology of Euclidean space](poincare-lemma-euclidean.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)

## Sources

- R. Bott and L. W. Tu, [*Differential Forms in Algebraic Topology*](https://doi.org/10.1007/978-1-4757-3951-0), Springer GTM 82, 1982, Ch. I, §5, Theorem 5.4 and Remark 5.7, pp. 44–47.
- F. W. Warner, [*Foundations of Differentiable Manifolds and Lie Groups*](https://doi.org/10.1007/978-1-4757-1799-0), Springer GTM 94, 1983, Ch. 6.
