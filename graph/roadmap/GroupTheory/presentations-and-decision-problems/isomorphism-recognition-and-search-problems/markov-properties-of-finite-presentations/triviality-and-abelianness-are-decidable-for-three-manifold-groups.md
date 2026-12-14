# Triviality and abelianness are decidable for finite presentations of 3-manifold groups

There is an algorithm which, on input a finite presentation of a 3-manifold group $\pi$, decides whether $\pi$ is trivial, and one which decides whether $\pi$ is abelian. Both procedures are uniform under the promise and are not tests for the promise itself. Here a 3-manifold is compact and connected, as in the source, and a 3-manifold group is a group isomorphic to the fundamental group of one.

The source's proof: a finitely generated group is trivial if and only if each generator is trivial, and abelian if and only if each pair of generators commutes, and both can be checked with an algorithm for the word problem, which is uniformly solvable for 3-manifold groups.

## Depends on

- [Group](../../../group-basics/group.md)
- [Abelian group](../../../group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [The word problem is uniformly solvable for 3-manifold groups](uniform-word-problem-for-three-manifold-groups.md)

## Proof depends on

None.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, "Decision problems for 3-manifolds and their fundamental groups", in *Interactions between Low-Dimensional Topology and Mapping Class Groups*, Geometry & Topology Monographs 19, 2015, pp. 201–236, doi:10.2140/gtm.2015.19.201; read as arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2> (Corollary 4.9 with its proof).
