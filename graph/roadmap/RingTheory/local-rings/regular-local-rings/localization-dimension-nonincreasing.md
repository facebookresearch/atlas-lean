# Localization does not increase projective dimension or global dimension

Fix a [commutative ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $R$, a multiplicatively closed subset $S \subseteq R$, an $R$-[module](../../../Algebra/modules/module.md) $M$ and an integer $n$, and write $S^{-1}R$ and $S^{-1}M$ for the [localizations](../../../Algebra/modules/module-localization.md) of $R$ and of $M$ at $S$.

1. Passing to $S^{-1}$ keeps a bound on [projective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md): if $\operatorname{pd}_R M \le n$, then $\operatorname{pd}_{S^{-1}R} S^{-1}M \le n$.
2. The same holds for [global dimension](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md): when the global dimension of $R$ is finite and at most $n$, the global dimension of $S^{-1}R$ is finite and at most $n$.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Projective dimension of an object](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)
- [Global dimension of a ring](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

- Localization is exact
- Localization of a projective module is projective

## Expansion

- Prove that localization is exact (The Stacks project authors, 2026, Tag 00CS, Proposition 10.9.12).
- Prove that a localization of a projective module is projective (stated without proof in The Stacks project authors, 2026, Tag 05A3, Lemma 10.94.1(4), with $S^{-1}M=M\otimes_RS^{-1}R$ as in the proof of Tag 00O8).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Lemma 10.109.13,
  <https://stacks.math.columbia.edu/tag/00O8>.
