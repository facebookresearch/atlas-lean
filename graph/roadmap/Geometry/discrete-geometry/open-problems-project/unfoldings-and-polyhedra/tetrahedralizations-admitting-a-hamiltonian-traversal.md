# Tetrahedralizations admitting a Hamiltonian traversal

Let $P\subseteq\mathbb R^3$ be a three-dimensional convex polytope with vertex set $V$. Consider a partition of $P$ into closed tetrahedra with pairwise disjoint interiors. Each tetrahedron is spanned by four noncoplanar points of $V$; no additional (Steiner) vertices are allowed.

The dual graph has one vertex for each tetrahedron. Two distinct tetrahedra are adjacent exactly when they share a whole triangular face.

**Question as posed (TOPP 29).** Does every such $P$ admit a partition of this kind whose dual graph has a Hamiltonian path? In other words, can the tetrahedra of some such partition be ordered so that each occurs once and consecutive ones share a triangular face?

## Depends on

- [Convex polytope](../../part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the solid and its original vertices.
- [Dimension of a convex polytope](../../part-01/platonic-solids-and-regular-polytopes/dim.md): the affine dimension must be three.
- [Closed tetrahedron spanned by four points](../../part-03/acute-triangulations-of-the-cube/tetra-hull.md): here the four points must be noncoplanar.
- [Polyhedral subdivisions](../../../../Topology/algebraic-topology/homotopy-theory/adapting-families-of-maps-to-open-covers/subdivision.md): the simplicial complex covering $P$ in the face-to-face formulation.
- [Purity](../../../../Topology/not-yet-classified/pseudomanifold/is-pure.md) with $r=4$: every face lies in a tetrahedron.
- [Facet adjacency](../../../../Topology/not-yet-classified/pseudomanifold/is-facet-adjacent.md) with $r=4$: distinct tetrahedra are adjacent exactly when they have three vertices in common.
- [Graph with a Hamiltonian path](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-path.md): the traversal condition on the dual graph.

## Proof depends on

The question does not assume an answer.

## Expansion

Clarify whether TOPP requires a face-to-face partition even when four vertices of $P$ are coplanar. In that formulation, two distinct tetrahedra must be disjoint or meet in a common vertex, a whole common edge or a whole common triangular face. The point sets in Escalona, Fabila-Monroy and Urrutia have no four coplanar points; TOPP states no such restriction.

## Sources

- [The Open Problems Project, problem 29](https://topp.openproblem.net/p29).
  *Hamiltonian Tetrahedralizations*, Statement and Partial and Related Results, revision of 16 December 2026 (read 23 December 2026).
- Escalona, Fabila-Monroy and Urrutia, [Hamiltonian tetrahedralizations with Steiner points](https://doi.org/10.1007/s40590-015-0080-8), for the distinction between the original and augmented vertex sets.
  Version read: arXiv:1210.5484v1 (2012), §1, pp. 1–2, for the general-position assumption, the dual graph and the variant with Steiner points.
