# Gromov's two-ball theorem

Let $n\ge1$ be an integer and let $R_1,R_2,R>0$ be real. In $\mathbb C^n$ use the [standard symplectic form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md) $\omega_{\mathrm{std}}$ and write $B^{2n}(r)$ for the closed ball of capacity $r$ defined in [Symplectic packing of closed balls](symplectic-packing-of-closed-balls.md); its interior is the open ball of capacity $r$.

Suppose $B^{2n}(R_1)$ and $B^{2n}(R_2)$ admit a [symplectic packing](symplectic-packing-of-closed-balls.md) into $\operatorname{int}B^{2n}(R)$. Then

$$
R_1+R_2<R.
$$

## Depends on

- [Symplectic packing of closed balls](symplectic-packing-of-closed-balls.md).
- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md).
- [Standard Symplectic Form](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/symplectic-vector-spaces/standard-symplectic-form.md)

## Proof depends on

- [Symplectic manifold and symplectomorphism](../linear-and-local-symplectic-geometry/symplectic-manifold-and-symplectomorphism.md)
- [Genus-zero Gromov–Witten invariants](../pseudoholomorphic-curves-and-gromov-witten-theory/genus-zero-gromov-witten-invariants-and-quantum-cohomology.md)
- [Kontsevich stable maps and Gromov convergence](../pseudoholomorphic-curves-and-gromov-witten-theory/kontsevich-stable-maps-and-gromov-topology.md)
- [Strict volume inequality for symplectic ball packings](strict-volume-inequality-for-symplectic-ball-packings.md)

## Expansion

For $n=1$ use the [strict volume inequality](strict-volume-inequality-for-symplectic-ball-packings.md) (area). The blowup steps below are for $n\ge2$; for $n=1$ the exceptional divisors are points and contain no lines.

- Prove that compactifying the target ball to $\mathbb{CP}^n(R)$ and blowing up symplectically at the two embedded balls gives a symplectic manifold (stated without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7).
- Prove that the second homology of that blowup contains the line class $A$ and the classes $E_1,E_2$ of lines in the two exceptional divisors (stated without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7).
- Prove that the genus-zero Gromov–Witten invariant of the blowup in the class $A-E_1-E_2$ is well defined and nonzero (stated without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7 and footnote 4).
- Prove that a nonzero genus-zero invariant in a class gives, for every tame almost complex structure, a [stable map](../pseudoholomorphic-curves-and-gromov-witten-theory/kontsevich-stable-maps-and-gromov-topology.md) in that class (stated without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7).
- Prove that such a stable map has nonnegative symplectic energy (stated without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7).
- Prove that every stable map in the class $A-E_1-E_2$ of that blowup has symplectic energy $R-R_1-R_2$ (stated without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7).
- Prove that a packing of $B^{2n}(R_1)$ and $B^{2n}(R_2)$ into $\operatorname{int}B^{2n}(R)$ extends to a packing of slightly larger closed balls (used without proof in Siegel and Yao, 2023, arXiv:2312.13224v1, Section 7).

## Sources

- K. Siegel and Y. Yao, "On symplectic packing problems in higher dimensions", *Math. Ann.* 392 (2025), 5361–5392, <https://doi.org/10.1007/s00208-025-03221-7>. Authors' version: arXiv:2312.13224v1, <https://arxiv.org/abs/2312.13224>. Locators: arXiv:2312.13224v1, Theorem 1.1 and Section 7, proof review and its footnote.
- M. Gromov, "Pseudo holomorphic curves in symplectic manifolds", *Invent. Math.* 82 (1985), 307–347, <https://doi.org/10.1007/BF01388806>.
- arXiv:2312.13224v1 (2023), read; published as K. Siegel and Y. Yao, *Math. Ann.* 392 (2025), 5361–5392.
