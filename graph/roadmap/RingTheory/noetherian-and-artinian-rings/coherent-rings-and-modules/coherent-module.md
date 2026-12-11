# Coherent module over a commutative ring

Fix a commutative ring $R$ with identity. An $R$-module $M$ is **coherent** if it has a finite generating set and if, for each finitely generated submodule $N\subseteq M$, the module $N$ has a finite presentation over $R$. The second condition is on the submodule itself, not on the quotient $M/N$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Proof depends on

None; this is a definition.

## Expansion

The remaining statement prerequisite is finite presentation of a module over the base ring.

## Related results

- [Finite presentation of a module](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 05CV](https://stacks.math.columbia.edu/tag/05CV), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), definition of a coherent module.
