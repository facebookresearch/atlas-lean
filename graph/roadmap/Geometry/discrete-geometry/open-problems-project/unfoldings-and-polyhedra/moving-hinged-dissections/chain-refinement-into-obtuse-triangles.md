# Refining a hinged figure into an open chain of obtuse triangles

Every hinged figure with simple oriented polygonal pieces has a refinement consisting of an open chain of similarly oriented strictly obtuse triangles, hinged at their acute vertices. The number of triangles is at most three times the sum of the vertex counts of the original pieces. Refinement preserves the ability to realize every planar configuration of the original figure; it does not require a continuous motion of the original pieces into the smaller pieces.

The refinement is built in three steps: triangulate the pieces, detach hinges until the figure is tree-like, and split each triangle at its incenter. Hinging the resulting triangles at the endpoints of their bases in the order of the boundary traversal of the tree-like figure gives the chain, with the obtuse vertices on the same side of the oriented bases.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md); a refining map is surjective, isometric and orientation-preserving on each piece, with the interiors of the pieces not overlapping in their images, preserving the cyclic order at each hinge and creating no topological crossing (Abbott et al., §2.2), and it carries planar configurations along.

## Proof depends on

- [Triangulating the pieces of a hinged figure](triangulating-the-pieces-of-a-hinged-figure.md)
- [Detaching hinges makes a hinged figure tree-like](detaching-hinges-makes-a-hinged-figure-treelike.md)
- [The incenter split of a triangle into three strictly obtuse triangles](incenter-split-of-a-triangle-into-obtuse-triangles.md)
- Refinement is transitive (Abbott et al., §2.2, Lemma 3)
- The boundary of a tree-like hinged figure is a single cycle through every edge of every piece (Abbott et al., §2.1), along which the split triangles are hinged at their base endpoints (§4.2, Theorem 12).

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §2.1–2.2 for hinged figures, refinement and the boundary traversal, and §4.2, Theorem 12 with Figure 10.
