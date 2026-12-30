# Finite presentations that are trivial or aspherical with undecidable triviality

There is a recursive sequence of finite presentations on one fixed alphabet, each defining either the trivial group or a group whose presentation is aspherical, such that the set of indices of the trivial ones is recursively enumerable but not recursive.

A finite presentation $\langle X \mid R \rangle$ of a [finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md) is *aspherical* if its presentation $2$-complex, with one vertex, one edge for each letter of $X$ and one $2$-cell for each word of $R$, has contractible universal cover. A group $Q$ is *perfect* if it equals its [commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md) $[Q, Q]$.

**Theorem (Collins and Miller).** There are a finite alphabet $X$ and finite sets $R_n$, for $n \in \mathbb N$, of words in the letters $X^{\pm 1}$, forming a recursive sequence, all of the same size and that size larger than $|X|$, with the following properties:

1. for every $n$, either $Q_n = \langle X \mid R_n \rangle$ is the trivial group or the presentation $\langle X \mid R_n \rangle$ is aspherical;
2. the indices $n$ for which $Q_n$ is trivial form a set that is [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md) but not [recursive](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Moreover, as Bridson and Wilton observe, the sequence can be chosen so that in addition every $Q_n$ is perfect and the second integral homology group, the [Schur multiplier](../../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md) $H_2(Q_n; \mathbb Z)$, is infinite whenever $Q_n$ is not trivial.

## Depends on

- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Commutator subgroup of a group](../../../commutators-and-engel-conditions/commutator-subgroup.md)
- [The Schur multiplier of a group](../../../finite-p-groups/schur-multipliers-of-p-groups/schur-multiplier.md)

## Proof depends on

- [Abelianization of a presentation by exponent sums](../../finite-generation-and-presentation/generators-relations-and-presentations-of-groups/finitely-presented-groups/one-relator-groups/abelianization-coordinates.md): $H_1(Q_n; \mathbb Z)$ from the presentation, which picks out the perfect $Q_n$.
- [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md): an aspherical presentation complex is a $K(Q_n, 1)$.
- [Cellular chains compute singular homology](../../../../Topology/algebraic-topology/homology-cohomology/cellular-homology.md): $H_2$ of the presentation complex is the kernel of the cellular boundary map from $2$-chains to $1$-chains.

## Expansion

This node is still to be broken down. A good expansion adds a separate page stating Collins and Miller's Theorem 3.1, which the part of this page from Addendum 3.2 would link; and pages for the fact that the homology of a group is the singular homology of an Eilenberg–MacLane space $K(Q, 1)$, used to compute $H_2(Q_n; \mathbb Z)$ from the presentation complex, and for the first integral homology of a group as its abelianization, used for the perfectness test (Section 3.1, p. 8); and links them here.

## Sources

- Martin R. Bridson and Henry Wilton, *On the difficulty of presenting finitely presentable groups*, Groups Geom. Dyn. 5 (2011), no. 2, 301–325, https://doi.org/10.4171/GGD/129 (not read; unverified); read in arXiv:1003.5117v2, whose numbering and pages are used here: Theorem 3.1 and Addendum 3.2 with the paragraph between them (Section 3.1, p. 8).
- Donald J. Collins and Charles F. Miller III, *The word problem in groups of cohomological dimension 2*, in *Groups St. Andrews 1997 in Bath, I*, London Math. Soc. Lecture Note Ser. 260, Cambridge Univ. Press, 1999, pp. 211–218 (not read; unverified); cited in the paper above.
