# Chase’s product test for coherence

For a commutative ring $R$ with identity the following conditions are equivalent:

1. $R$ is a coherent ring.
2. For every set $A$ and every family $(Q_\alpha)_{\alpha\in A}$ of flat $R$-modules, the direct product $\prod_{\alpha\in A} Q_\alpha$ is flat over $R$.
3. For every set $A$, the product module $\prod_{\alpha\in A}R$ is flat over $R$.

These are unrestricted direct products, not direct sums indexed by $A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)

## Proof depends on

- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Tensor product with a product and finite generation](../../modules/flat-modules-and-exact-tensor-products/tensor-with-a-product-and-finite-generation.md)
- [Tensor product with a product and finite presentation](../../modules/flat-modules-and-exact-tensor-products/tensor-with-a-product-and-finite-presentation.md)

## Expansion

- Prove that a module $M$ over a commutative ring $R$ with identity is flat if and only if $I \otimes_R M \to M$ is injective for every finitely generated ideal $I$ of $R$ (The Stacks Project, Lemma 10.39.5, Tag 00HD).

## Related results

- [Finite presentation of a module](../../modules/nakayama-and-finite-modules/finite-presentation.md)
- [The universal property of the tensor product of modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Projective semimodules are flat](../../modules/flat-modules-and-exact-tensor-products/projective-semimodules-are-flat.md)
- [Flatness of a direct sum is tested on its summands](../../modules/flat-modules-and-exact-tensor-products/flatness-of-a-direct-sum.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 05CZ](https://stacks.math.columbia.edu/tag/05CZ), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, the three equivalent conditions and their proof, attributed there to Chase, Theorem 2.1.
- The Stacks Project, *Algebra*, [Tag 00HD](https://stacks.math.columbia.edu/tag/00HD), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, flatness test on finitely generated ideals.
- The Stacks Project, *Algebra*, [Tag 059J](https://stacks.math.columbia.edu/tag/059J), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, comparison of tensor products and products for finite generation.
- The Stacks Project, *Algebra*, [Tag 059K](https://stacks.math.columbia.edu/tag/059K), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, comparison of tensor products and products for finite presentation.
