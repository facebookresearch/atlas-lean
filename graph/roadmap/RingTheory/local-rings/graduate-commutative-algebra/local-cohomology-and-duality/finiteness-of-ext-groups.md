# Finiteness of Ext groups

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md),
and let $M$ and $N$ be
[finitely generated $R$-modules](../../../modules/finitely-generated-module.md).
Then the [Ext group](ext-groups-of-modules.md) $\operatorname{Ext}^i_R(M,N)$
is a [finitely generated $R$-module](../../../modules/finitely-generated-module.md)
for every integer $i$.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Ext groups of modules](ext-groups-of-modules.md)

## Proof depends on

- [Finite generation and finite presentation over a Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/finite-presentations.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Submodules inherit the Noetherian property](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/submodules.md)
- [Quotients of Noetherian modules are Noetherian](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/quotient-modules.md)

## Expansion

Proof inputs:
- Prove that a finitely generated module over a Noetherian ring has a resolution by finite free modules, by iterating finite presentations on the kernels (cited in the proof of Stacks Lemma 10.71.9).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.71 (Ext groups), Lemma 10.71.9.
