# Volume obstruction for higher-dimensional symplectic ball packing

Fix integers $n\ge3$ and $k\ge1$, and positive real numbers $R,r_1,\ldots,r_k$. In $\mathbb C^n$ use the standard symplectic form $\omega_{\mathrm{std}}$ and the closed capacity balls $B^{2n}(r)$.

Suppose there is a [symplectic packing](symplectic-packing-of-closed-balls.md): smooth topological embeddings on open neighborhoods of the source balls preserve $\omega_{\mathrm{std}}$ throughout those neighborhoods, and their closed-ball images are pairwise disjoint and contained in $\operatorname{int}B^{2n}(R)$. Then

$$
\sum_{i=1}^{k}r_i^n\le R^n.
$$

The hypotheses exclude empty packings and zero capacities; when $k=1$, pairwise disjointness is vacuous.

## Depends on

- [Closed symplectic balls and capacity normalization](closed-symplectic-ball.md).
- [Symplectic packings of closed balls](symplectic-packing-of-closed-balls.md).
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md).

## Proof depends on

- [Volume of the unit ball](../../../../../../Analysis/partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md), for the volume of $B^{2n}(r)$ by scaling.
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md).
- The volume-preservation argument for the disjoint packing in Siegel and Yao, arXiv:2312.13224v1, Section 1.1, immediately preceding Theorem 1.1.

## Expansion

Provide linked proof-dependency pages for the source's assertion that symplectic embeddings preserve the standard Liouville volume form, and for the Liouville volume $r^n/n!$ of $B^{2n}(r)$, obtained from the [volume of the unit ball](../../../../../../Analysis/partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md) by scaling to Euclidean radius $\sqrt{r/\pi}$.

## Sources

- K. Siegel and Y. Yao, "On symplectic packing problems in higher dimensions", *Math. Ann.* 392 (2025), 5361–5392, <https://doi.org/10.1007/s00208-025-03221-7>. Authors' version: arXiv:2312.13224v1, <https://arxiv.org/abs/2312.13224>. Locator: arXiv:2312.13224v1, Section 1.1, volume-obstruction paragraph immediately preceding Theorem 1.1.
