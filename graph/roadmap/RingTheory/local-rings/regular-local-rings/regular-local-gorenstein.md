# A regular local ring is Gorenstein

Every [regular local ring](regular-local-ring.md) is a
[Gorenstein local ring](../depth-and-regular-sequences/gorenstein-local-ring.md).

## Proof sketch

A regular local ring $R$ of dimension $d$ has global dimension $d$, so
$\operatorname{Ext}^{d+1}_R(M, R) = 0$ for every $R$-module $M$, and $R$ has injective
dimension at most $d$ over itself.

## Expansion

A good expansion of this node links, under Proof depends on, the results its proof uses that have no page of their own: that a module $K$ with $\operatorname{Ext}^i_R(R/I, K) = 0$ for all ideals $I$ and all $i > d$ has injective dimension at most $d$ (Stacks Lemma 15.71.2).

## Depends on

- [Regular local ring](regular-local-ring.md)
- [Gorenstein local ring](../depth-and-regular-sequences/gorenstein-local-ring.md)

## Proof depends on

- [Serre's homological characterization of regular local rings](../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md)
- [Baer's criterion for injective modules](../../../Algebra/modules/baer-criterion.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Lemma 47.21.3, <https://stacks.math.columbia.edu/tag/0DW6>.
