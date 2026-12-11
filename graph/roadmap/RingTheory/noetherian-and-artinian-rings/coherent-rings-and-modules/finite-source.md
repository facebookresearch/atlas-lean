# Maps from a finite module into a coherent module

Let $u:N\to M$ be a linear map of modules over a commutative ring $R$ with identity. Assume $N$ is finitely generated and $M$ is coherent. The kernel $\ker u$ is finitely generated; the image $u(N)$ and the cokernel $M/u(N)$ are both coherent over $R$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../../Algebra/modules/range-linear-map.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)
- [Coherent module over a commutative ring](coherent-module.md)

## Proof depends on

- [Finitely generated submodules of a coherent module](finite-submodule.md)
- [Exact pair of maps and exact sequences of groups](../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Expansion

Needed are finite generation of an image, finite generation of relations for a surjection onto a finitely presented module, and the finite-presentation rules for the preimage of a finite submodule in a quotient. This proof does not assume the source coherent.

## Related results

- [Finite generation of the kernel of a map onto a finitely presented module](https://github.com/facebookresearch/atlas-lean/blob/7fcde7c1821a1ec7fff9c31749b392d644801751/graph/roadmap/Algebra/modules/finite-presentations-of-modules/relations-in-a-surjection-from-a-finite-module.md)
- [Finite presentation of a module](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 05CW](https://stacks.math.columbia.edu/tag/05CW), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), part (2) and its proof.
- The Stacks Project, *Algebra*, [Tag 0519](https://stacks.math.columbia.edu/tag/0519), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), finite generation and finite presentation in a short exact sequence, used in that proof.
