# Braid groups contain finitely presented subgroups with unsolvable conjugacy and membership problems

**Theorem (Kim and Koberda).** For every sufficiently large $n$ there is a [finitely presented](../../finite-generation-and-presentation/finitely-presented-group.md) subgroup $H$ of the [braid group](../endomorphisms-of-braid-groups/braid-group.md) $B_n$ such that:

1. the [conjugacy problem](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md) of $H$ is unsolvable: for some finite presentation of $H$, no algorithm decides, given two words in its generators, whether the elements they represent are conjugate in $H$;
2. the [membership problem](../../membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md) of $H$ in $B_n$ is unsolvable: no algorithm decides, given a word in the standard generators of $B_n$, whether the element it represents lies in $H$.

Here an algorithm is a multi-stack machine, as in [decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Braid group on n strands](../endomorphisms-of-braid-groups/braid-group.md)
- [Group](../../../group-basics/group.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Membership problem for a subset of a finitely generated group](../../membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some right-angled Artin group has a finitely presented subgroup with unsolvable conjugacy and membership problems](../subgroups-of-right-angled-artin-groups/raag-subgroup-unsolvable-conjugacy-membership.md)
- [Every right-angled Artin group embeds in a pure braid group](../pure-braid-groups/every-raag-embeds-in-a-pure-braid-group.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Computable translation of signed words](../../word-problem-for-groups/exists-computable-word-translation.md)
- [Subset Membership many One Reducible](../../membership-and-equation-problems/subset-membership-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. The word problem is solvable in every finitely presented subgroup of a braid group (p. 4).

## Sources

- S.-H. Kim and T. Koberda, *Anti-trees and right-angled Artin subgroups of braid groups*, Geometry & Topology 19(6) (2015), 3289–3306, doi:10.2140/gt.2015.19.3289 (not read; unverified), read as arXiv:1312.6465v4, <https://arxiv.org/abs/1312.6465v4>: Corollary 7, p. 3, with the definitions of the two problems there; the word problem, p. 4; and the proof of Corollary 7, p. 13, from Bridson's theorem, quoted as Theorem 18, and Theorem 1. The source states the conjugacy problem for $H$ without naming a presentation; the page states it for some finite presentation of $H$.
