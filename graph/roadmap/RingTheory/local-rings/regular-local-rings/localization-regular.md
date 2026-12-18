# Localizations of a regular local ring are regular

Let $R$ be a [regular local ring](regular-local-ring.md) and $\mathfrak p$ a prime ideal of
$R$. Then $R_{\mathfrak p}$ is a regular local ring.

## Proof sketch

By [Serre's criterion](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md) $R$ has finite global dimension.
Projective resolutions localize, so $R_{\mathfrak p}$ has finite global dimension as well, and
Serre's criterion again makes it regular.

## Depends on

- [Regular local ring](regular-local-ring.md)
- [Prime ideal of a commutative ring](../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [Serre's homological characterization of regular local rings](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md)
- [Localization does not increase projective dimension or global dimension](localization-dimension-nonincreasing.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Lemma 10.110.6,
  <https://stacks.math.columbia.edu/tag/065U>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Lemma 10.109.13,
  <https://stacks.math.columbia.edu/tag/00O2>.
