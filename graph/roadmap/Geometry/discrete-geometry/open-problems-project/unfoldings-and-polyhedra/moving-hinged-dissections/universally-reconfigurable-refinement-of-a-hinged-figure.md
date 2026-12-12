# A hinged refinement whose planar configurations are connected by motion

Every hinged figure with simple oriented polygonal pieces has an open-chain refinement such that any two planar configurations of the refinement are joined by a continuous motion through legal planar configurations. This refinement has at most three times as many pieces as the total number of vertices counted over the pieces of the original figure. Every legal placement of the original figure induces a legal placement of the refinement in the same region. The theorem does not assert a motion of the original, unrefined figure.

The chain refinement supplies an open chain of strictly obtuse triangles hinged at their acute vertices. Each triangle is then a strictly slender adornment of the segment between those vertices, and the source's proof applies the straightening theorem for open chains of strictly slender adornments to straighten one configuration and reverse the straightening of the other, joining the two through a common straight placement, with every hinge kept as an identification of piece vertices throughout. Only the case in which every adornment is a triangle is needed.

A good expansion adds a page stating that straightening theorem for open chains of strictly slender triangles, resting on a refereed source.

Status: Theorem 4 of the preprint arXiv:0901.1322v1 proves straightening for legal open chains of strictly slender polygonal adornments; polygonal adornments that are not strictly slender can lock a chain. The search of the arXiv listing and Crossref on 12 December 2026 did not locate a refereed version.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations of a hinged figure](../planar-configurations-of-a-hinged-figure.md): no overlap of piece interiors and no topological crossing at coincident hinges, with legal boundary contact allowed; a refining map is surjective onto the coarser figure, isometric and orientation-preserving on each piece, with the interiors of the pieces not overlapping in their images, preserving the cyclic order at each hinge and creating no topological crossing (Abbott et al., §2.2), and it carries planar configurations along (Lemma 2).

## Proof depends on

- [Refining a hinged figure into an open chain of obtuse triangles](chain-refinement-into-obtuse-triangles.md), with the acute vertices of each triangle as the base endpoints
- The straightening theorem for open polygonal chains adorned with strictly slender adornments (Abbott et al., §4.1, Theorem 11, quoting Abbott, Demaine and Gassend, Theorem 4)
- [Slender and strictly slender adornments](slender-and-strictly-slender-adornments.md)

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §2.2, Lemma 2, and §4, Theorem 9 with its proof, which uses Theorems 11 and 12.
