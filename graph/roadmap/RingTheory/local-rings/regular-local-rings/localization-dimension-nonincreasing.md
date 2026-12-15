# Localization does not increase projective dimension or global dimension

Let $R$ be a [ring](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md). Let $M$ be an $R$-[module](../../../Algebra/modules/module.md). Let $S \subset R$ be a multiplicative subset. Let $n$ be an integer. Let $S^{-1}R$ be the [localization](../../../Algebra/modules/module-localization.md) of $R$ with respect to $S$ and $S^{-1}M$ the localization of $M$ with respect to $S$.

1. If $M$ has [projective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md) $\leq n$, then $S^{-1}M$ has projective dimension $\leq n$ over $S^{-1}R$.
2. If $R$ has finite [global dimension](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md) $\leq n$, then $S^{-1}R$ has finite global dimension $\leq n$.

## Depends on

- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)
- [Projective dimension of an object](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)
- [Global dimension of a ring](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Expansion

- Prove that localization is exact (Stacks, Proposition 10.9.12, Tag 00CS).
- Prove that a localization of a projective module is projective (Stacks, Lemma 10.94.1(4), Tag 05A3).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Lemma 10.109.13,
  <https://stacks.math.columbia.edu/tag/00O8>.
