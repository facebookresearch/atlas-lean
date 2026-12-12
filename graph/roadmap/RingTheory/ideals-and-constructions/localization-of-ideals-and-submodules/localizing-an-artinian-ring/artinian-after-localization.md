# A localization of a commutative Artinian ring is Artinian

Let $R$ be a commutative Artinian ring with identity, $S$ a multiplicative submonoid, and $L$ a commutative semiring equipped with an $R$-algebra structure exhibiting it as the localization at $S$. Then $L$ is Artinian: its ideals satisfy the descending chain condition.

This holds for any such localization, not just localization at the complement of a prime ideal. The statement does not require $S$ to be finite, its elements to be non-zero-divisors, or $L$ to be nonzero.

## Related results

- [Every fraction in a localization of an Artinian ring comes from the ring](surjective-localization-map.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.localization_artinian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L98 "IsArtinianRing.localization_artinian").
