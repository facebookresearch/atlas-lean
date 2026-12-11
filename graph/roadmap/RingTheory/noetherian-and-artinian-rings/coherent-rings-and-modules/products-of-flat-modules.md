# Chase’s product test for coherence

For a commutative ring $R$ with identity the following conditions are equivalent:

1. $R$ is a coherent ring.
2. For every set $A$ and every family $(Q_\alpha)_{\alpha\in A}$ of flat $R$-modules, the direct product $\prod_{\alpha\in A} Q_\alpha$ is flat over $R$.
3. For every set $A$, the product module $\prod_{\alpha\in A}R$ is flat over $R$.

These are unrestricted direct products, not direct sums indexed by $A$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-ideal-criterion.md)
- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)

## Proof depends on

- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-ideal-criterion.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Expansion

The proof tests flatness on finitely generated ideals and uses the tensor-to-product comparison map: surjectivity detects finite generation and bijectivity detects finite presentation. The unrestricted product and these comparison statements are still needed locally.

## Related results

- [Finite presentation of a module](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)
- [The universal property of the tensor product of modules](https://github.com/facebookresearch/atlas-lean/blob/439746485007683c674b388df748a751d5bb6704/graph/roadmap/LinearAlgebra/multilinear-algebra/tensor-products-and-extension-of-scalars/tensor-products-of-modules/universal-property.md)
- [Projective semimodules are flat](https://github.com/facebookresearch/atlas-lean/blob/1768ef0e0a29c734ce2f5eb7e77e7801e43bab38/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/projective-semimodules-are-flat.md)
- [Flatness of a direct sum is tested on its summands](https://github.com/facebookresearch/atlas-lean/blob/1768ef0e0a29c734ce2f5eb7e77e7801e43bab38/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/flatness-of-a-direct-sum.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 05CZ](https://stacks.math.columbia.edu/tag/05CZ), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), the three equivalent conditions and their proof, attributed there to Chase, Theorem 2.1.
- The Stacks Project, *Algebra*, [Tag 00HD](https://stacks.math.columbia.edu/tag/00HD), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), flatness test on finitely generated ideals.
- The Stacks Project, *Algebra*, [Tag 059J](https://stacks.math.columbia.edu/tag/059J), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), comparison of tensor products and products for finite generation.
- The Stacks Project, *Algebra*, [Tag 059K](https://stacks.math.columbia.edu/tag/059K), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), comparison of tensor products and products for finite presentation.
