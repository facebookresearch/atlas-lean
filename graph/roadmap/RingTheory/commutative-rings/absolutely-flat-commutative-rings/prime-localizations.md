# Absolute flatness via primes and local fields

For a commutative ring $R$ with identity the following conditions are equivalent:

1. Every $R$-module is flat.
2. $R$ is reduced (its only nilpotent is zero) and all its prime ideals are maximal.
3. For every prime ideal $P$ of $R$, the localization $R_P$ is a field.

The reducedness requirement is part of the second condition; no Noetherian hypothesis is imposed.

## Depends on

- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)
- [Nilradical of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)
- [Absolutely flat commutative ring](definition.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Radical of an ideal](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Idempotent generators of finitely generated ideals](../pure-ideals-and-finitely-generated-idempotent-id/idempotent-generator.md)
- [A pure ideal equals its square](../pure-ideals-and-finitely-generated-idempotent-id/square-of-a-pure-ideal.md)
- [Idempotents and clopen subsets of the prime spectrum](../../ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotents-and-clopen-subsets.md)
- [An ideal of a commutative ring with identity is maximal iff the quotient is a field](../ideals-and-ideal-operations/maximal-ideal-field.md)
- [Ideal tests for absolute flatness](ideal-tests.md)
- [Elementwise criterion for pure ideals](../pure-ideals-and-finitely-generated-idempotent-id/pure-iff-forall-exists-eq-mul.md)
- [Radical of an ideal](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [Nonzero elements in a reduced local semiring of dimension at most zero](reduced-local-semiring.md)
- [Flatness over a localization and over the original semiring](flatness-after-localization.md)
- [A maximal-localization test for flatness over the base](testing-over-the-base.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)

## Expansion

- Prove that if every $R$-module is flat, then every principal ideal $(f)$ of $R$ equals $(e)$ for an idempotent $e$ (The Stacks Project, Tag 092F, proof of (1) ⇒ (3)).
- Prove that if every $R$-module is flat, then every standard open $D(f)$ of $\operatorname{Spec}R$ is both open and closed (The Stacks Project, Tag 092F, proof of (1) ⇒ (3), and Tag 00EC).
- Prove that if every standard open of $\operatorname{Spec}R$ is closed, then every prime ideal of $R$ is maximal (The Stacks Project, Tag 04MG).
- Prove that a nilpotent $f$ with $(f)=(e)$ for an idempotent $e$ is $0$ (The Stacks Project, Tag 092F, proof of (1) ⇒ (3)).
- Prove that if every local ring of $R$ at a prime is a field, then every $R$-module is flat (The Stacks Project, Tag 092F, proof of (4) ⇒ (2), and Tag 00HT).

## Sources

- The Stacks Project, *More on Algebra*, [Tag 092F](https://stacks.math.columbia.edu/tag/092F), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, equivalence of conditions (2), (3) and (4), and their proof.
- The Stacks Project, *Commutative Algebra*, [Tag 04MG](https://stacks.math.columbia.edu/tag/04MG), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, equivalence of conditions (6) and (8).
