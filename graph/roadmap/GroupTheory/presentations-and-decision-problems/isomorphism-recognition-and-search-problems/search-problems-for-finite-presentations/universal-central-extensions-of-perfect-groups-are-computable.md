# Universal central extensions of finitely presented perfect groups are computable

Every perfect group has a universal central extension, with kernel its second integral homology group, and from a finite presentation of the group, a finite presentation of the extension and words generating the kernel are computable.

Let $Q$ be a [group](../../../group-basics/group.md). A [central extension](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md) of $Q$ is written as its surjection $\pi \colon \widetilde Q \to Q$, whose kernel lies in the centre of $\widetilde Q$. It is *universal* if each central extension $\pi' \colon E \to Q$ receives exactly one homomorphism $f \colon \widetilde Q \to E$ with $\pi' \circ f = \pi$. A group is *perfect* if it equals its [commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md).

**Lemma.** Every perfect group $Q$ admits a universal central extension $\pi \colon \widetilde Q \to Q$, and for it:

1. the kernel of $\pi$ is isomorphic to the [Schur multiplier](../../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md) $H_2(Q; \mathbb Z)$, so that the sequence $1 \to H_2(Q; \mathbb Z) \to \widetilde Q \xrightarrow{\pi} Q \to 1$ is [exact](../../../../Algebra/modules/exact-sequence-groups.md);
2. $\widetilde Q$ is perfect and $H_2(\widetilde Q; \mathbb Z) = 0$.

Moreover, there is an algorithm which, for perfect $Q$ given by a [finite presentation](../../finite-generation-and-presentation/finitely-presented-group.md), returns a finite presentation of $\widetilde Q$ on the same generators, together with finitely many words in these generators that generate the kernel of $\pi$.

## Depends on

- [Group](../../../group-basics/group.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Central extension](../../../extensions-and-cohomology/semidirect-products-and-split-extensions/central-extension.md)
- [Commutator subgroup of a group](../../../commutators-and-engel-conditions/commutator-subgroup.md)
- [The Schur multiplier of a group](../../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)

## Proof depends on

- [Abelianization of a presentation by exponent sums](../../finite-generation-and-presentation/generators-relations-and-presentations-of-groups/finitely-presented-groups/one-relator-groups/abelianization-coordinates.md): membership of a word in the commutator subgroup of a free group, by its exponent sums.

## Expansion

This node is still to be broken down. A good expansion adds pages for Hopf's formula for the Schur multiplier and for the construction of a perfect group's universal central extension, for the group $F/R$, as $[F, F]/[F, R]$, behind Proposition 3.3; for Proposition 3.4, the explicit presentation of $\widetilde Q$ on the generators of $Q$, which the paper cites to Bridson's Corollary 3.6 (p. 9), and for the fact that the normal closure of finitely many words in a free group of finite rank is [recursively enumerable](../../decision-problems-in-free-abelianized-extensions/is-recursively-enumerable.md), behind the search for the words $c_i$ in the algorithm (Section 3.2, p. 9); and links them here.

## Sources

- Martin R. Bridson and Henry Wilton, *On the difficulty of presenting finitely presentable groups*, Groups Geom. Dyn. 5 (2011), no. 2, 301–325, https://doi.org/10.4171/GGD/129 (not read; unverified); read in arXiv:1003.5117v2, whose numbering and pages are used here: Proposition 3.3, Proposition 3.4 and Addendum 3.5 (Section 3.2, p. 9).
- John Milnor, *Introduction to algebraic K-theory*, Annals of Mathematics Studies 72, Princeton University Press, 1971, pp. 43–47 (not read; unverified); cited in the paper above for Proposition 3.3.
- Martin R. Bridson, *Decision problems and profinite completions of groups*, J. Algebra 326 (2011), 59–73, https://doi.org/10.1016/j.jalgebra.2010.06.019, Corollary 3.6 (not read; unverified); cited in the paper above for Proposition 3.4.
