# Finiteness, abelianness, solvability, freeness and solvability of the word problem are undecidable for finite presentations

No algorithm decides, given a finite presentation, whether the presented group is finite, abelian, nilpotent, solvable, free or torsion-free, or whether it has solvable word problem.

**Theorem (Adian; Rabin).** Let $P$ be one of the following properties of groups: being finite, abelian, nilpotent, solvable, free or torsion-free, or having solvable word problem. Then there is no algorithm that decides, given a finite presentation, whether the group it presents has $P$.

Conventions: each property is considered separately, and the input is an arbitrary finite presentation. Being trivial is covered by the same argument; see the page on triviality.

## Depends on

- [Solvable word problem](../../word-problem-for-groups/word-problem-solvable.md)
- [Group](../../../group-basics/group.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Adian–Rabin theorem: Markov properties of finitely presented groups are undecidable](adian-rabin-theorem.md)
- [Novikov–Boone theorem (unsolvability of the word problem)](../../word-problem-for-groups/novikov-unsolvable.md)
- [Markov property of finitely presented groups](markov-property-of-fp-groups.md)
- [Abelianness is a Markov property](abelianness-is-markov.md)
- [Subgroups of nilpotent groups are nilpotent](../../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/subgroups-of-nilpotent-groups-are-nilpotent.md)
- [A group that embeds in a solvable group is solvable](../../../soluble-finite-groups/derived-series-and-solvability/a-group-embedding-in-a-solvable-group-is-solvable.md)
- [Torsion-freeness under an injective monoid homomorphism](../../../semigroups-and-monoids/monoid-and-group-homomorphisms/torsion-freeness-under-an-injective-homomorphism.md)
- [Nielsen–Schreier theorem](../../../free-groups/free-groups-and-actions-on-trees/nielsen-schreier-theorem.md)

## Expansion

Abelianness satisfies the Markov condition by the separate abelian case. For the uniform witness argument, verify that the trivial group is finitely presented and has each of the seven properties.

The subgroup-inheritance argument uses the facts that subgroups of finite, abelian, nilpotent, solvable or torsion-free groups retain the corresponding property; that subgroups of free groups are free by Nielsen–Schreier; and that finitely generated subgroups of groups with solvable word problem have solvable word problem. The last fact applies in particular to finitely presented subgroups.

For the explicit negative witnesses in that argument, verify that the free group on two generators is finitely presented, infinite, nonabelian, neither nilpotent nor solvable, and that the cyclic group of order two is finitely presented, not free and not torsion-free. For solvability of the word problem, use the finitely presented group with unsolvable word problem given by Novikov–Boone. Subgroup inheritance rules out an embedding of each negative witness into any finitely presented group with the corresponding property. The positive witness and the embedding obstruction give the Markov condition, and Adian–Rabin then gives undecidability for each property separately.

## Sources

- Bjorn Poonen, *Undecidable problems: a sampler*, in: Interpreting Gödel: Critical Essays (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, https://doi.org/10.1017/CBO9780511756306.015, read in the copy arXiv:1204.0299v2, whose Section 6.4 ("Properties of groups") lists these properties as Markov properties because they are inherited by subgroups, so that each case is a special case of Theorem 6.2 there.
- Michael O. Rabin, *Recursive unsolvability of group theoretic problems*, Ann. of Math. (2) 67 (1958), no. 1, 172–194, https://doi.org/10.2307/1969933, cited beside the survey read above.
