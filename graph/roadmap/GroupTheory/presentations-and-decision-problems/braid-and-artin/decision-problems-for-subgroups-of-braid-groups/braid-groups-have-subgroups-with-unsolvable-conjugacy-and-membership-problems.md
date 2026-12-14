# Braid groups contain finitely presented subgroups with unsolvable conjugacy and membership problems

For every sufficiently large $n$ there is a finitely presented subgroup $H$ of the braid group $B_n$ whose conjugacy problem is unsolvable and whose membership problem in $B_n$ is unsolvable.

For all $n$ sufficiently large there exists a finitely presented subgroup $H < B_n$ such that (Corollary 7 of the source):

1. the conjugacy problem for $H$ is unsolvable: no algorithm decides, given two elements of $H$ as words in its generators, whether they are conjugate in $H$;
2. the membership problem for $H$ is unsolvable: no algorithm decides, given a word in the generators of $B_n$, whether the element it represents lies in $H$.

## Depends on

- [Braid group on n strands](../endomorphisms-of-braid-groups/braid-group.md)
- [Membership problem for a subset of a finitely generated group](../../membership-and-equation-problems/submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Group](../../../group-basics/group.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Every right-angled Artin group is a quasi-isometrically embedded subgroup of a pure braid group](right-angled-artin-groups-embed-in-pure-braid-groups.md)

## Proof depends on

- [Some right-angled Artin group has a finitely presented subgroup with unsolvable conjugacy and membership problems](../subgroups-of-right-angled-artin-groups/raag-subgroup-unsolvable-conjugacy-membership.md)

## Proof sketch

Bridson's result gives a fixed finitely presented subgroup $H$ of a right-angled Artin group with both problems unsolvable. Embed the ambient group in a pure braid group, and hence in $B_n$ for all sufficiently large $n$ by adding trivial strands. Intrinsic conjugacy is unchanged under this embedding. For membership, substitute the fixed braid words for the ambient generators. Injectivity makes membership of the resulting braid in the embedded copy of $H$ equivalent to membership of the input element in $H$.

## Sources

- S. Kim and T. Koberda, "Anti-trees and right-angled Artin subgroups of braid groups", Geometry & Topology 19 (2015), no. 6, 3289–3306, https://doi.org/10.2140/gt.2015.19.3289; [arXiv:1312.6465v4](https://arxiv.org/abs/1312.6465v4) (Corollary 7, Theorem 18 and the proofs of Corollaries 6 and 7 in Section 5.6, of arXiv:1312.6465v4).
