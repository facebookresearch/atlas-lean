# The word problem is uniformly solvable for 3-manifold groups

There is an algorithm which, on input a finite presentation of a 3-manifold group $\pi$ and a word $w$ in its generators, decides whether $w$ represents the identity of $\pi$; one algorithm works for all 3-manifold groups. The input is promised to present such a group; the algorithm need not halt on other presentations. Here a 3-manifold is compact and connected, as in the source, and a 3-manifold group is a group isomorphic to the fundamental group of one.

The source's proof: 3-manifold groups are residually finite, and the word problem is uniformly solvable for finitely presented residually finite groups, by enumerating both the consequences of the relators and the homomorphisms to finite groups.

## Depends on

- [Group](../../../group-basics/group.md)
- [Finitely presented group](../../finite-generation-and-presentation/finitely-presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The fundamental group of every 3-manifold is residually finite](three-manifold-groups-are-residually-finite.md)

## Proof depends on

- [Uniform word problem for finitely presented residually finite groups](../../word-problem-for-groups/word-problem-finitely-presented-residually-finite.md)

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, "Decision problems for 3-manifolds and their fundamental groups", in *Interactions between Low-Dimensional Topology and Mapping Class Groups*, Geometry & Topology Monographs 19, 2015, pp. 201–236, doi:10.2140/gtm.2015.19.201; read as arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2> (Theorem 4.1 and the paragraph after Theorem 4.2, with Lemma 4.3).
