# Coherence in a short exact sequence of modules

Let $0\to L\to M\to N\to0$ be a short exact sequence of modules over a commutative ring $R$ with identity. If any two of $L,M,N$ are coherent over $R$, the remaining module is coherent as well.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Coherent module over a commutative ring](coherent-module.md)

## Proof depends on

- [Kernels and cokernels of maps between coherent modules](coherent-maps.md)
- [Finitely generated submodules of a coherent module](finite-submodule.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md)

## Expansion

The extension direction requires the short exact sequence on a finitely generated submodule of the middle term, its image and its inverse image in the submodule, and the finite-presentation extension rule.

## Related results

- [Extensions of finitely presented modules](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/finite-presentation-extension.md)
- [Finite generation of the kernel of a map onto a finitely presented module](https://github.com/facebookresearch/atlas-lean/blob/7fcde7c1821a1ec7fff9c31749b392d644801751/graph/roadmap/Algebra/modules/finite-presentations-of-modules/relations-in-a-surjection-from-a-finite-module.md)
- [Finite presentation of a module](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 05CW](https://stacks.math.columbia.edu/tag/05CW), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), part (4) and its proof.
- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), parts (1), (2) and (5) for extensions and kernels.
