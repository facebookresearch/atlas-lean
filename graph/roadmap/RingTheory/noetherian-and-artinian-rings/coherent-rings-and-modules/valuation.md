# Valuation domains are coherent

Every valuation domain is a coherent ring. Here the valuation domain is a commutative integral domain $V$ with fraction field $K$ such that, for every nonzero $x\in K$, either $x\in V$ or $x^{-1}\in V$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)

## Proof depends on

- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)

## Expansion

The proof requires that a finitely generated ideal of a valuation domain is principal, that a nonzero principal ideal in a domain is free of rank one, and that finite free modules are finitely presented.

## Related results

- [Valuation subrings of a field](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [The ideal ordering characterizes valuation rings](https://github.com/facebookresearch/atlas-lean/blob/6e1014c77afdddf2beee6a453635a497c75b9edf/graph/roadmap/RingTheory/valuation-rings/discrete-valuation-rings/comparable-ideals.md)
- [Finite presentation of a module](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 0EWV](https://stacks.math.columbia.edu/tag/0EWV), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), valuation-ring example and its proof.
- The Stacks Project, *Algebra*, [Tag 090Q](https://stacks.math.columbia.edu/tag/090Q), revision [`58aa52616ac4dd2abbe09658e4f090f126371076`](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex), valuation-ring criterion using finitely generated ideals.
