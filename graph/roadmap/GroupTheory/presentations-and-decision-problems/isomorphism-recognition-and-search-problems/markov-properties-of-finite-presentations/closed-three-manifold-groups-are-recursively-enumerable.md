# Closed 3-manifold groups have a recursively enumerable set of finite presentations

There is an algorithm that takes as input a finite presentation of a group $\pi$ and, if $\pi$ is isomorphic to the fundamental group of a closed 3-manifold, halts and outputs a finite triangulation of a closed 3-manifold $N$ with $\pi_1 N \cong \pi$; on presentations of other groups it does not halt. Hence the set of finite presentations of closed 3-manifold groups is recursively enumerable. Here a 3-manifold is compact and connected, as in the source, and a 3-manifold group is a group isomorphic to the fundamental group of one.

## Depends on

- [Group](../../../group-basics/group.md)
- [Closed topological 3-manifold](../../../../Topology/manifolds-geometric-topology/linearity-of-3-manifold-groups/closed3-manifold.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Classification of surfaces](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md), to recognize a 2-sphere among connected closed triangulated surfaces

## Expansion

A good expansion links Moise's finite triangulation theorem for compact topological 3-manifolds, the enumeration of closed connected triangulated 3-manifolds via 2-sphere vertex links (Corollary 3.2), and the algorithm that reads a group presentation from a triangulation's 2-skeleton. The proof of Lemma 3.3 dovetails the search over those triangulations with the search for mutually inverse homomorphisms on pairs of presentations. The latter enumerates finite witnesses that relators map to the identity and that the compositions are identities on generators (Lemmas 1.3–1.4).

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, "Decision problems for 3-manifolds and their fundamental groups", in *Interactions between Low-Dimensional Topology and Mapping Class Groups*, Geometry & Topology Monographs 19, 2015, pp. 201–236, doi:10.2140/gtm.2015.19.201; read as arXiv:1405.6274v2, <https://arxiv.org/abs/1405.6274v2> (Lemmas 1.3–1.4, Theorem 3.1, Corollary 3.2 and Lemma 3.3 with its proof).
