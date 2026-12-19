# Being the fundamental group of a closed 3-manifold is undecidable for finite presentations

No algorithm decides, given a finite presentation of a group, whether the group is isomorphic to the fundamental group of a closed 3-manifold.

A *closed 3-manifold* is a compact, connected 3-manifold without boundary (in the source all 3-manifolds are compact and connected), as on the page [closed topological 3-manifold](../../../../Topology/manifolds-geometric-topology/linearity-of-3-manifold-groups/closed3-manifold.md); a group is a *closed 3-manifold group* if it is isomorphic to the fundamental group of one. An instance is a finite presentation $\langle X \mid R \rangle$.

**Theorem (Aschenbrenner, Friedl and Wilton).** There is no algorithm that takes as input a finite presentation for a group $\pi$ and decides whether $\pi$ is the fundamental group of a closed $3$-manifold (Lemma 3.4 of arXiv:1405.6274v2).

The source's proof: the trivial group is the fundamental group of the 3-sphere, and triviality, undecidable for finite presentations in general, is decidable for presentations of 3-manifold groups. A hypothetical algorithm deciding membership in the class of closed 3-manifold groups would first reject the presentations of other groups and then decide triviality of the rest, so it would decide triviality of all finite presentations.

## Depends on

- [Group](../../../group-basics/group.md)
- [Closed topological 3-manifold](../../../../Topology/manifolds-geometric-topology/linearity-of-3-manifold-groups/closed3-manifold.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Triviality and abelianness are decidable for finite presentations of 3-manifold groups](triviality-and-abelianness-are-decidable-for-three-manifold-groups.md)

## Proof depends on

- [Spheres in real inner product spaces of dimension at least three are simply connected](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected-space-sphere-of-three-l.md), applied to the unit sphere in $\mathbb R^4$
- [Triviality of finitely presented groups is undecidable](triviality-of-finite-presentations-undecidable.md)

## Remarks

The class is nevertheless [recursively enumerable](closed-three-manifold-groups-are-recursively-enumerable.md). The survey also gives an alternative via the [Adian–Rabin theorem](adian-rabin-theorem.md), using $\mathbb Z^4$ as an example of a group that embeds in no 3-manifold group.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, "Decision problems for 3-manifolds and their fundamental groups", in *Interactions between Low-Dimensional Topology and Mapping Class Groups*, Geometry & Topology Monographs 19, 2015, pp. 201–236, doi:10.2140/gtm.2015.19.201; read as arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2> (Lemma 3.4 and its discussion; Lemma 3.3 for the contrasting semidecision result).
