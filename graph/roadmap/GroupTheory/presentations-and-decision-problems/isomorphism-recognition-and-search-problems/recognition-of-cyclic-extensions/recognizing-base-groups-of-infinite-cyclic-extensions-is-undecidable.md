# Recognizing finitely generated-by-cyclic groups is undecidable

No algorithm decides, from a finite presentation of a group with first Betti number $1$, whether the kernel of its map onto $\mathbb{Z}$ is finitely generated (or finitely presented, abelian, finite, or free).

For a property $\mathcal{P}$ of groups, a group $G$ is $\mathcal{P}$-by-$\mathbb{Z}$ if it has a normal subgroup $K$ with property $\mathcal{P}$ and $G/K \cong \mathbb{Z}$. A finitely generated group with first Betti number $1$ has exactly one normal subgroup with quotient $\mathbb{Z}$, so for the groups considered here the base group $K$ is unique. For each property $\mathcal{P}$ among finitely generated, finitely presented, abelian, finite and free, no algorithm decides, on input a finite presentation of a group with Betti number $1$, whether it presents a $\mathcal{P}$-by-$\mathbb{Z}$ group (Theorem 5.3 of the source).

The source's proof: given a finite presentation $\langle X \mid R \rangle$ of a group $K$, first use Smith normal form on the relator exponent-sum matrix to decide whether the abelianization of $K$ is trivial, answering that $K$ is non-trivial if it is not; otherwise $K \ast \mathbb{Z} = \langle X, t \mid R \rangle$ has Betti number $1$, and it is $\mathcal{P}$-by-$\mathbb{Z}$ exactly when $K$ is trivial. An algorithm for the theorem's problem would therefore decide triviality of finitely presented groups, contradicting the Adian–Rabin theorem.

## Depends on

- [Group](../../../group-basics/group.md)
- [Normal subgroup](../../../group-basics/normal-subgroup.md)
- [Quotient group by a normal subgroup](../../../group-basics/quotient-group.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The base group of K ∗ ℤ for K with finite abelianization](base-group-of-a-free-product-with-the-integers.md)
- [The Betti number determines which free abelian quotients exist and are unique](betti-number-and-extensions-by-free-abelian-groups.md), for the uniqueness of the base group

## Proof depends on

- [Smith normal form with a divisibility chain](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/smith-normal-form/exists-smith-normal-form-dvd-chain.md)
- [Triviality of finitely presented groups is undecidable](../markov-properties-of-finite-presentations/triviality-of-finite-presentations-undecidable.md)

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008; locators follow [arXiv:1509.05879v2](https://arxiv.org/abs/1509.05879v2) (Lemma 2.1, Theorem 5.3 with its proof).
