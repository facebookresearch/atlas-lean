# A reduced ring localized at a minimal prime is a field

Let $R$ be a reduced commutative ring with identity: every nilpotent element of $R$ is zero.
A minimal prime of $R$ is a prime ideal minimal under inclusion among all prime ideals of $R$.
For any such prime $\mathfrak p$, the localization $R_{\mathfrak p}$ obtained by inverting all elements
of $R\setminus\mathfrak p$ is a field.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Nilradical of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Proof depends on

- [Extension and contraction of ideals along a ring homomorphism](../ideals-and-ideal-operations/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Radical of an ideal](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [The radical of an ideal localized at a minimal prime over it](localized-radical.md)

## Expansion

The remaining statements are preservation of reducedness under localization and the identification of the
nonzero fractions at a minimal prime as units.

## Related results

- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Sources

- Stacks Project, [Tag 00EU](https://stacks.math.columbia.edu/tag/00EU), Lemma 10.25.1, the field conclusion for a reduced ring at a minimal prime (as rendered on 2026-12-20, copy accessed 22:49 UTC).
- Stacks Project, [Tag 00EW](https://stacks.math.columbia.edu/tag/00EW), Lemma 10.25.2, the opening of the proof, for the fields in the product (as rendered on 2026-12-20, copy accessed 22:49 UTC).
- For the conventions on reducedness and localization, see the mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsReduced`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L190-L192 "IsReduced") and [`IsLocalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L98-L102 "IsLocalization").
