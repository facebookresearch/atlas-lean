# Localization does not increase projective dimension or global dimension

Let $R$ be a ring. Let $M$ be an $R$-module. Let $S \subset R$ be a multiplicative subset. Let $n$ be an integer. Let $S^{-1}R$ be the localization of $R$ with respect to $S$ and $S^{-1}M$ the localization of $M$ with respect to $S$, as in [Localization at a prime ideal](localization-at-prime.md).

No further hypotheses are imposed; $R = 0$, $M = 0$ and $n < 0$ are allowed.

1. If $M$ has [projective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md) $\leq n$, then $S^{-1}M$ has projective dimension $\leq n$ over $S^{-1}R$.
2. If $R$ has finite [global dimension](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md) $\leq n$, then $S^{-1}R$ has finite global dimension $\leq n$.

## Depends on

- [Localization at a prime ideal](localization-at-prime.md)
- [Projective dimension of an object](../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)
- [Global dimension of a ring](../../syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)

## Proof depends on

- The Stacks Project, version a04446e (28 July 2026), Section 10.9, Proposition 10.9.12, tag 00CS (exactness of localization).
- The Stacks Project, version a04446e (28 July 2026), Section 10.94, Lemma 10.94.1, tag 05A3, item 4 (a localized projective module is projective).
- For a projective $R$-module $P$, the identification of $S^{-1}P$ with $P \otimes_R S^{-1}R$.

## Expansion

A good expansion of this page links, under Proof depends on, pages for exactness of localization (Stacks Project, Section 10.9, Proposition 10.9.12, tag 00CS), for that a localized projective module is projective (Stacks Project, Section 10.94, Lemma 10.94.1, tag 05A3, item 4), and for the identification, for a projective $R$-module $P$, of $S^{-1}P$ with $P \otimes_R S^{-1}R$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Lemma 10.109.13,
  <https://stacks.math.columbia.edu/tag/00O8>.
