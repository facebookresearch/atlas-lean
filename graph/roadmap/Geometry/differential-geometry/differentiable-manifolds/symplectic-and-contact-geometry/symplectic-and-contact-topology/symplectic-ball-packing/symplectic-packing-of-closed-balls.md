# Symplectic packings of closed balls

Fix integers $n\ge1$ and $k\ge1$, and positive real numbers $R,r_1,\ldots,r_k$. Use the closed balls $B^{2n}(r)$ and [standard symplectic form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md) $\omega_{\mathrm{std}}$ defined in [Closed symplectic balls and capacity normalization](closed-symplectic-ball.md).

A symplectic packing of these closed source balls into $\operatorname{int}B^{2n}(R)$ consists of open sets $U_i\subset\mathbb C^n$ containing $B^{2n}(r_i)$ and smooth topological embeddings $f_i:U_i\to\mathbb C^n$, for $i=1,\ldots,k$, such that

$$
f_i^*\omega_{\mathrm{std}}=\omega_{\mathrm{std}}\quad\text{on }U_i,
$$

$$
f_i(B^{2n}(r_i))\subset\operatorname{int}B^{2n}(R)\quad(1\le i\le k),
$$

and

$$
f_i(B^{2n}(r_i))\cap f_j(B^{2n}(r_j))=\varnothing\quad(i\ne j).
$$

For $k=1$, disjointness is vacuous. Empty packings and zero capacities are excluded.

## Depends on

- [Closed symplectic balls and capacity normalization](closed-symplectic-ball.md).
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md).
- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)

## Proof depends on

None.

## Sources

- K. Siegel and Y. Yao, "On symplectic packing problems in higher dimensions", *Math. Ann.* 392 (2025), 5361–5392, <https://doi.org/10.1007/s00208-025-03221-7>. Authors' version: arXiv:2312.13224v1, <https://arxiv.org/abs/2312.13224>. Locators: arXiv:2312.13224v1, Section 1.1, the packing embedding preceding Theorem 1.1, and Theorem 1.1.
