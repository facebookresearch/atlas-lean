# Recognizing P-by-Z groups among groups of first Betti number one is undecidable

For each of the properties finitely generated, finitely presented, abelian, finite and free, no algorithm decides, for a group of first Betti number $1$ given by a finite presentation, whether the group is an extension of a group with that property by $\mathbb Z$.

**Theorem (Cavallo, Delgado, Kahrobaei and Ventura).** Let $\mathcal P$ be one of the properties fg, fp, abelian, finite and free of the page on [P-by-Z groups](p-by-z-groups.md). No algorithm takes a group $G$ whose [first Betti number](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md) is $1$, given by a [finite presentation](../../finite-generation-and-presentation/finitely-presented-group.md), and [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $G$ is $\mathcal P$-by-$\mathbb Z$.

## Depends on

- [Groups that are P-by-Z](p-by-z-groups.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Triviality of finitely presented groups is undecidable](../markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md): the problem reduced from.
- [Free products of the integers with groups of finite abelianization](free-products-of-the-integers-with-groups-of-finite-abelianization.md): applied to $K \ast \mathbb Z$ for a perfect finitely presented group $K$.
- [Abelianization and first Betti number of a finitely presented group are computable](abelianization-of-a-finite-presentation-is-computable.md): the triviality test and the Betti number.
- [The first Betti number detects infinite cyclic quotients and their uniqueness](first-betti-number-detects-infinite-cyclic-quotients.md): $K \ast \mathbb Z$ has first Betti number $1$.
- [Presentation of a free product of presented groups](../../finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/presentation-of-a-free-product.md): $\langle X, t \mid R \rangle$ presents $K \ast \mathbb Z$.
- [Presentation of a cyclic group](../../presentations-of-standard-groups/presentation-of-a-cyclic-group.md): $\langle t \mid \ \rangle$ presents $\mathbb Z$.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md): the map from $\langle X \mid R \rangle$ to $\langle X, t \mid R \rangle$ is computable.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): a decision procedure for the problem would decide the composed question.
- [Decidable predicates are closed under conjunction](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/and-3.md): triviality as the conjunction of a trivial abelianization and the decided question.
- [A group is finitely generated exactly when it is a quotient of a free group on a finite set](../../../free-groups/reduced-words-and-normal-forms/finitely-generated-iff-quotient-of-free-group.md): $K \ast \mathbb Z$ is finitely generated.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: Theorem 5.3 and its proof (Section 5, p. 11), with the computation of the Betti number after Lemma 2.1 (p. 4).
