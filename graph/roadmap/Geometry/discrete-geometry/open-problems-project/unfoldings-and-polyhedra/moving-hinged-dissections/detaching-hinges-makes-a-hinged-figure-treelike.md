# Detaching hinges makes a hinged figure tree-like

Every hinged figure has a tree-like refinement with the same pieces: while the incidence graph has a cycle, remove one edge of that cycle, that is, detach the corresponding piece from that hinge. Each removal detaches one piece from one hinge and keeps the pieces; the removed edge lies on a cycle, so the incidence graph stays connected and the result is a hinged figure refining the original. The process stops because the incidence graph is finite. A hinged figure is tree-like when its incidence graph is a tree (Abbott et al., §2.1).

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md); a refining map is surjective, isometric and orientation-preserving on each piece, with the interiors of the pieces not overlapping in their images, preserving the cyclic order at each hinge and creating no topological crossing (Abbott et al., §2.2), and it carries planar configurations along.

## Proof depends on

- Refinement is transitive (Abbott et al., §2.2, Lemma 3)

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §4.2, the second paragraph of the proof of Theorem 12 (the refinement called $H$ there), with §2.1 for tree-like figures.
