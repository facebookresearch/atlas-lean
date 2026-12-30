# Abelianization and first Betti number of a finitely presented group are computable

For a finitely presented group, one can decide from generators and relators whether its abelianization is trivial, and compute its first Betti number.

**Lemma.** There is an algorithm that takes finite sets $X$ and $R$ with $G = \langle X \mid R \rangle$, a [finite presentation](../../finite-generation-and-presentation/finitely-presented-group.md), [determines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether the [abelianization](../../../commutators-and-engel-conditions/abelianization.md) of $G$ is trivial, and computes $b(G)$, its [first Betti number](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md).

## Depends on

- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Abelianization of a group](../../../commutators-and-engel-conditions/abelianization.md)
- [First Betti number of a group](../../../free-groups/automorphisms-of-free-groups/finite-index-subgroups-of-automorphism-groups-of/first-betti-rank.md)

## Proof depends on

- [Abelianization of a presentation by exponent sums](../../finite-generation-and-presentation/generators-relations-and-presentations-of-groups/finitely-presented-groups/one-relator-groups/abelianization-coordinates.md): the abelianization as a quotient of $\mathbb Z^X$ by the exponent-sum vectors of the relators.
- [Structure theorem for finitely generated modules over a principal ideal domain, invariant factor form](../../../../Algebra/modules/structure-theorem-invariant-factor-form.md)

## Expansion

This node is still to be broken down. A good expansion adds a page for an algorithm computing the [Smith normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/smith-normal-form.md) of an integer matrix by elementary row and column operations, and links it here.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: the statement, which the paper gives without proof in the paragraph after Lemma 2.1 (p. 4) and in step (i) of the proof of Theorem 5.3 (p. 11). The proof is derived here.
