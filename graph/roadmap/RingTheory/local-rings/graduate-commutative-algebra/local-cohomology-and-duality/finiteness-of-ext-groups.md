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

- Prove that homotopic maps of complexes induce the same maps on cohomology (stated without proof in The Stacks project authors, 2026, Tag 00LR, Lemma 10.71.3).
- Prove that for any two free resolutions $F_\bullet$ and $G_\bullet$ of $M$ and every $i$, the groups $H^i(\operatorname{Hom}_R(F_\bullet,N))$ and $H^i(\operatorname{Hom}_R(G_\bullet,N))$ are isomorphic (The Stacks project authors, 2026, Tag 00LO, Lemma 10.71.5).
- Prove that if $R$ is Noetherian and $M$ is finitely generated, then $M$ has a free resolution in which every $F_j$ is a finitely generated free $R$-module (The Stacks project authors, 2026, Tag 00LO, proof of Lemma 10.71.1).

## Sources

- The Stacks Project, read 16 December 2026, Tag 00LO (Section 10.71, Ext groups), Lemma 10.71.9.
