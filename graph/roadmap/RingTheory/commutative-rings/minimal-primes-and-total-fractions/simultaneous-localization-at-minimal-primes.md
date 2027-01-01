# Injectivity of simultaneous localization at the minimal primes

Let $R$ be a reduced commutative ring with identity: every nilpotent element of $R$ is zero.
A minimal prime of $R$ is a prime ideal minimal under inclusion among all prime ideals of $R$.
Let $\operatorname{Min}(R)$ be the set of all these primes. For each $\mathfrak p\in\operatorname{Min}(R)$,
write $R_{\mathfrak p}$ for the localization at the complement of $\mathfrak p$.

The simultaneous localization map into the product of the minimal-prime fields is an injective ring homomorphism:

$$
R\longrightarrow\prod_{\mathfrak p\in\operatorname{Min}(R)}R_{\mathfrak p},
\qquad x\longmapsto (x/1)_{\mathfrak p\in\operatorname{Min}(R)}.
$$

There is no finiteness assumption on the index set. For the zero ring the index set is empty and the map
sends the sole element to the empty tuple.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Nilradical of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)
- [A reduced ring localized at a minimal prime is a field](field-at-a-minimal-prime.md)
- [Product of a family of commutative rings](../../ideals-and-constructions/products-of-rings-and-fields/product-of-commutative-rings.md)

## Proof depends on

- [The radical as an intersection of minimal primes over an ideal](intersection-of-minimal-primes-over-an-ideal.md)
- [Radical of an ideal](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Expansion

Separate the kernel of a single localization at a minimal prime from the kernel of the map to an arbitrary
product of rings. Include the empty family in the product statement.

## Related results

- [The radical of an ideal is the intersection of the prime ideals containing it](../ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)

## Sources

- Stacks Project, [Tag 00EW](https://stacks.math.columbia.edu/tag/00EW), Lemma 10.25.2, the second statement and its proof, for the simultaneous localization map (as rendered on 2026-12-20, copy accessed 22:49 UTC).
- Stacks Project, [Tag 00E0](https://stacks.math.columbia.edu/tag/00E0), Lemma 10.17.2, the first, fourth and seventh statements, for the empty spectrum, minimal primes below a given prime and the radical as an intersection of primes (as rendered on 2026-12-20, copy accessed 22:50 UTC).
- For the conventions on reducedness and localization, see the mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsReduced`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Basic.lean#L190-L192 "IsReduced") and [`IsLocalization`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L98-L102 "IsLocalization").
