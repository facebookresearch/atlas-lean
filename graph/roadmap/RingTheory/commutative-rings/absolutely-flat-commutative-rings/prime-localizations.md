# Absolute flatness via primes and local fields

For a commutative ring $R$ with identity the following conditions are equivalent:

1. Every $R$-module is flat.
2. $R$ is reduced (its only nilpotent is zero) and all its prime ideals are maximal.
3. For every prime ideal $P$ of $R$, the localization $R_P$ is a field.

The reducedness requirement is part of the second condition; no Noetherian hypothesis is imposed.

## Depends on

- [Absolutely flat commutative ring](definition.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Radical of an ideal](../products-and-powers-of-ideals/radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../products-and-powers-of-ideals/radical-intersection-primes.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../maximal-ideal-field.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Ideal tests for absolute flatness](ideal-tests.md)
- [Elementwise criterion for pure ideals](../pure-ideals-and-finitely-generated-idempotent-id/pure-iff-forall-exists-eq-mul.md)
- [Radical of an ideal](../products-and-powers-of-ideals/radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../products-and-powers-of-ideals/radical-intersection-primes.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Nonzero elements in a reduced local semiring of dimension at most zero](reduced-local-semiring.md)
- [Flatness over a localization and over the original semiring](flatness-after-localization.md)
- [A maximal-localization test for flatness over the base](testing-over-the-base.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-ideal-criterion.md)

## Expansion

For the forward implication, the proof of Stacks 092F uses idempotent generators of pure principal ideals and the link between their vanishing sets and the absence of strict prime chains. The converse uses flatness over fields and the local flatness criterion. These links must be assembled for the ring-wide equivalence.

## Sources

- The Stacks Project, *More on Algebra*, [Tag 092F](https://stacks.math.columbia.edu/tag/092F), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, equivalence of conditions (2), (3) and (4), and their proof.
