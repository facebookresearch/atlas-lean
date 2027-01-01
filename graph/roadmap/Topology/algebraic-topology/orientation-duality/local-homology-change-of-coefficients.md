# Change of coefficients in top local homology

Let $n\ge 0$ be an integer and let $M$ be a Hausdorff space in which every point has an open neighbourhood homeomorphic to $\mathbb R^n$. Let $R$ be a commutative ring with identity. For $x\in M$ and $A=\mathbb Z$ or $R$, write $H_n(M\mid x;A)=H_n(M,M\setminus\{x\};A)$ for relative singular homology.

For every $x\in M$ the following canonical map is an isomorphism of $R$-modules:

$$
\theta_x\colon H_n(M\mid x;\mathbb Z)\otimes_{\mathbb Z} R
\longrightarrow H_n(M\mid x;R),\qquad [z]\otimes r\longmapsto [z\otimes r].
$$

Here $z$ is an integral relative cycle, $r\in R$, and $R$ acts on the second tensor factor. If $\mu_x$ is an integral local orientation, then $\theta_x(\mu_x\otimes 1)$ freely generates the target: the map $r\mapsto\theta_x(\mu_x\otimes r)$ is an isomorphism from $R$ onto it.

## Depends on

- [Hausdorff space](../../general-topology/hausdorff-separation/hausdorff-space.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Relative singular homology of a pair of spaces](../homology-cohomology/singular-homology/relative-homology.md)
- [Relative singular homology with coefficients](../homology-cohomology/singular-homology/relative-homology-with-coefficients.md)
- [Abelian groups as integer modules](../../../Algebra/not-yet-classified/int-equivalence.md)
- [Tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-of-modules/formal-sums-of-bilinear-generators.md)
- [Local orientation of a manifold at a point](local-orientation.md)

## Proof depends on

- [Excision in relative singular homology](../homology-cohomology/excision.md)
- [Homotopy equivalences induce isomorphisms on singular homology](../homology-cohomology/singular-homology/homotopy-equivalence-homology-isomorphism.md)
- [Comparison of relative homology by isomorphisms on absolute homology](../../not-yet-classified/pair-sequence-exact/is-iso-relative-map-of-is-iso-absolute-m.md)
- [Integral homology of the disk relative to its boundary](../../not-yet-classified/disk-boundary/disk-boundary-integral-homology-iso.md)
- [Universal coefficient theorem for homology of pairs](universal-coefficient-homology-pairs.md)
- [Tensoring relative integral singular chains with a coefficient group](../../not-yet-classified/tensor-coefficients/chain-iso.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Right exactness of tensoring](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/right-exactness.md)
- [Tensor products of surjective module maps are surjective](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/surjections.md)
- [Tensoring with the base ring](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/base-ring-as-tensor-unit.md)

## Expansion

Describe the universal coefficient injection from the tensor product in terms of relative cycles. Establish the vanishing of integral local homology in degree $n-1$, taking negative chain groups to be zero when $n=0$.

## Sources

- ATLAS, [local singular homology](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/library/MathlibExt/AlgebraicTopology/SingularHomology/Local.lean#L35-L43) and [the tensor model of relative chains](https://github.com/facebookresearch/atlas-lean/blob/8c78b74b75557b8b2e6ff04335e2f16e5c1a5206/library/MathlibExt/AlgebraicTopology/SingularHomology/TensorCoefficients.lean#L128-L141), for the definitions. The main result is derived here.
- Fang Sun, [*An elementary proof for Poincare Duality with local coefficients*](https://arxiv.org/abs/1709.00569v1), preprint, 2017, §§1–2.2, pp. 1–2, for the notation $H_n(M\mid x;R)$ and the convention $\mu_x\otimes 1$ when $2\ne 0$ in $R$.
