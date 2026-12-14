# Localizations of a regular local ring are regular

Let $R$ be a [regular local ring](regular-local-ring.md) and $\mathfrak p$ a prime ideal of
$R$. Then $R_{\mathfrak p}$ is a regular local ring.

## Proof sketch

By [Serre's criterion](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md) $R$ has finite global dimension.
Projective resolutions localize, so $R_{\mathfrak p}$ has finite global dimension as well, and
Serre's criterion again makes it regular.

## Expansion

A good expansion of this node links, under Depends on, prime ideals and localization of a ring at a prime ideal, and, under Proof depends on, that localization does not increase projective dimension or global dimension, alongside Serre's criterion. Those proof steps use exactness of localization (Stacks Project, Section 10.9, Proposition 10.9.12, tag 00CS), that a localized projective module is projective (Stacks Project, Section 10.94, Lemma 10.94.1, tag 05A3, item 4), and the identification, for a projective $R$-module $P$, of $S^{-1}P$ with $P \otimes_R S^{-1}R$.

## Depends on

- [Regular local ring](regular-local-ring.md)
- [Prime ideal of a commutative ring](../../commutative-rings/prime-ideals-and-radicals/prime-ideal.md)
- [Localization at a prime ideal](localization-at-prime.md)

## Proof depends on

- [Serre's homological characterization of regular local rings](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md)
- [Localization does not increase projective dimension or global dimension](localization-dimension-nonincreasing.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Lemma 10.110.6,
  <https://stacks.math.columbia.edu/tag/065U>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Lemma 10.109.13,
  <https://stacks.math.columbia.edu/tag/00O2>.
