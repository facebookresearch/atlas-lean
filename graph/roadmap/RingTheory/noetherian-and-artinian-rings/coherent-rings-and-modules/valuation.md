# Valuation domains are coherent

Every valuation domain is a coherent ring. Here the valuation domain is a commutative integral domain $V$ with fraction field $K$ such that, for every nonzero $x\in K$, either $x\in V$ or $x^{-1}\in V$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)

## Proof depends on

- [Coherent commutative ring and its finitely generated ideals](coherent-ring.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Finite presentation of a module](../../modules/nakayama-and-finite-modules/finite-presentation.md)

## Expansion

The proof requires that a finitely generated ideal of a valuation domain is principal, that a nonzero principal ideal in a domain is free of rank one, and that finite free modules are finitely presented.

- Prove that every finitely generated ideal of a valuation domain is principal (Stacks Project, Tags 052K and 090Q).
- Prove that a nonzero principal ideal of a domain is a [free module](../../../LinearAlgebra/bases-and-dimension/free-module.md) of rank one (used without proof in Stacks Project, Tag 0EWV).
- Prove that a free module of rank one is [finitely presented](../../modules/nakayama-and-finite-modules/finite-presentation.md) (used without proof in Stacks Project, Tag 0EWV).

## Related results

- [Finite presentation of a module](../../modules/nakayama-and-finite-modules/finite-presentation.md)

## Sources

- The Stacks Project, *Algebra*, [Tag 0EWV](https://stacks.math.columbia.edu/tag/0EWV), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, valuation-ring example and its proof.
- The Stacks Project, *Algebra*, [Tag 090Q](https://stacks.math.columbia.edu/tag/090Q), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, valuation-ring criterion using finitely generated ideals.
- The Stacks Project, *Algebra*, [Tag 052K](https://stacks.math.columbia.edu/tag/052K), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, a subring of a field $K$ containing $x$ or $x^{-1}$ for every nonzero $x\in K$ is a valuation ring with fraction field $K$.
