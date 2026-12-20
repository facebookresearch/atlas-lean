# Vanishing of the hyperdeterminant along three zero corner edges

Let $V_i=\mathbb C^3$ for $i=1,2,3$, with ordered bases, and let $V=V_1\otimes V_2\otimes V_3$. Let $\Delta_{333}$ be a homogeneous degree-$36$ defining equation for the dual of the Segre variety in $\mathbb P(V^*)$. For $M\in V$ write $m_{ijk}$ for the tensor entries in the product basis, numbered from $1$ to $3$ in each factor.

If $m_{i11}=m_{1i1}=m_{11i}=0$ for each $i=1,2,3$, then $\Delta_{333}(M)=0$. No condition is imposed on the other entries.

## Depends on

- [The universal property of the tensor product of modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md)
- [Segre embedding](../../../../AlgebraicGeometry/schemes-and-morphisms/projective-schemes-and-adic-thickenings/segre-embedding/README.md), here the map taking three projective covectors to the line of their tensor product.
- The projective dual as the Zariski closure of the tangent hyperplanes, and the hyperdeterminant as a defining equation of the dual Segre hypersurface (Definitions 2.1–2.2 and the start of p. 4).

## Proof depends on

- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- The affine cone over the Segre tangent space at a decomposable point, given by varying one factor at a time, and the annihilation test for tangency (equations (1)–(3), pp. 3–4).

## Expansion

Handle the zero array without projectivizing it. For a nonzero array use the point of the Segre variety given by the three first dual basis vectors. Identify its affine tangent space and test the hyperplane defined by the array against all three summands, including their common line.

## Sources

- Murray Bremner, Jiaxiong Hu and Luke Oeding, [*The $3\times3\times3$ hyperdeterminant as a polynomial in the fundamental invariants for $\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)\times\mathrm{SL}_3(\mathbb C)$*](https://arxiv.org/pdf/1310.3257v2), arXiv:1310.3257v2 (17 February 2014), Definitions 2.1–2.2 and equation (1), p. 3; equations (2)–(3) and Lemma 2.3, p. 4; the implication used for this format at the start of the proof of Theorem 3.1, p. 5, and in §5 before Table 3, p. 8.
- The [arXiv record](https://arxiv.org/abs/1310.3257) announces publication in *Mathematics in Computer Science* and gives the journal reference and DOI (listing read 19 December 2026). Journal edition: [*Math. Comput. Sci.* **8** (2014), no. 2, 147–156](https://doi.org/10.1007/s11786-014-0186-9) (not read; unverified).
