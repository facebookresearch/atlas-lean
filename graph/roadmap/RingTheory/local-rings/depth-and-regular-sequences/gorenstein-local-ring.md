# Gorenstein local ring

A Noetherian local ring $R$ is *Gorenstein* if it has finite
[injective dimension](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)
as a module over itself. A Noetherian ring is Gorenstein if all of its localizations at primes are.

## Expansion

- Define the Ext groups $\operatorname{Ext}^i_R(M, N)$ of modules $M$, $N$ over a commutative ring $R$ (The Stacks Project, Section 10.71, Tag 00LO).

## Depends on

- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../local-rings-and-residue-fields/local-ring.md)
- [Injective dimension of an object](../../syzygies-and-resolutions/projective-and-global-dimension/injective-dimension.md)

## Proof depends on

None.

## Remarks

- Equivalently, $\operatorname{Ext}^i_R(\kappa, R) = 0$ for all $i \gg 0$, where $\kappa$ is the residue field
  (Stacks Lemma 47.21.5).
- The cited source defines a Noetherian local ring to be Gorenstein when $R[0]$ is a dualizing complex; since a
  Noetherian local ring has finite Krull dimension, its Lemma 47.21.6 shows that this is the same as finite
  injective dimension of $R$ over itself.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.21 (Gorenstein rings), Definition 47.21.1 and Lemmas 47.21.5
  and 47.21.6, <https://stacks.math.columbia.edu/tag/0DW6>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.60 (Dimension), Proposition 10.60.9, <https://stacks.math.columbia.edu/tag/00KD>.
