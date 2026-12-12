# Every fraction in a localization of an Artinian ring comes from the ring

Let $R$ be a commutative Artinian ring with identity, and let $S$ be a multiplicative submonoid of $R$. Let $L$ be a commutative semiring with an $R$-algebra structure that exhibits it as a localization of $R$ at $S$. The structure map $\lambda:R\to L$ is surjective:

$$\forall z\in L\quad\exists a\in R\quad z=\lambda(a).$$

In fraction notation, each fraction has a representative $a/1$. The assertion is about the image of the structure map, not about injectivity or uniqueness of the representative.

## Related results

- [Which elements of the base ring become units?](https://github.com/facebookresearch/atlas-lean/blob/60962f8532e26e2cc1ddebc2d2e0a273c960c848/graph/roadmap/RingTheory/ideals-and-constructions/localization-of-ideals-and-submodules/saturating-the-set-of-denominators/which-elements-map-to-units.md), for the separate question of which elements become invertible.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsArtinianRing.localization_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Artinian/Ring.lean#L85 "IsArtinianRing.localization_surjective").
