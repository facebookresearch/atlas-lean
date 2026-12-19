# Indecomposable modules are concentrated at one Artinian valuation localization

**Lemma (Couchot, localization step in the proof of Theorem 3.4).** Let $R$ be a commutative ring with identity. Suppose that for each maximal ideal $P$, the ideals of the localization $R_P$ are totally ordered by inclusion and every descending chain of these ideals stabilizes. For each nonzero indecomposable unital $R$-module $M$, there is exactly one maximal ideal $P$ for which $M_P=(R\setminus P)^{-1}M$ is nonzero. At that ideal the localization map $M\to M_P$ is an isomorphism of $R$-modules.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Indecomposable modules](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md)
- [Localization of a module at a multiplicatively closed subset](../../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md), to deduce Krull dimension zero from the Artinian localizations, as in the proof of Theorem 3.4, p. 6.
- Zero-dimensional commutative rings are clean: [Couchot, §1, Theorem 1.1, p. 2](https://arxiv.org/pdf/math/0510068v2#page=2). The preceding paragraph notes that these rings satisfy condition (2), which implies cleanness by (2) ⇒ (3).
- Over a clean ring, a nonzero indecomposable module has exactly one maximal ideal in its support and the localization map there is an isomorphism: [Couchot, §3, Proposition 3.2, (2) ⇒ (1) and the assertion following the equivalence, p. 4](https://arxiv.org/pdf/math/0510068v2#page=4).
- [Maximal localization maps of a Gelfand ring are surjective](gelfand-maximal-localization-surjective.md), for surjectivity of $R\to R_P$ and hence of $M\to M_P$, not for uniqueness of the maximal ideal in the support.

## Sources

- François Couchot, [*Indecomposable Modules and Gelfand Rings*](https://doi.org/10.1080/00927870601041615), *Communications in Algebra* **35** (2007), 231–241. [arXiv:math/0510068v2](https://arxiv.org/pdf/math/0510068v2), §1, introductory discussion and Theorem 1.1, (2) ⇒ (3), p. 2; §2, p. 3, for the valuation-ring convention; §3, Proposition 3.1, (2) ⇒ (3), and Proposition 3.2, (2) ⇒ (1) and the localization assertion, p. 4; localization step in the proof of Theorem 3.4, (8) ⇒ (1), (6), and (7), p. 6.
