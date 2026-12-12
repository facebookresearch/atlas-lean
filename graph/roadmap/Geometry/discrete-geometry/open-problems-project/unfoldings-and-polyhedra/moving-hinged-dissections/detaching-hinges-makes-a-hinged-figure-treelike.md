# Detaching hinges makes a hinged figure tree-like

Every hinged figure has a tree-like refinement with the same pieces: while the incidence graph has a cycle, remove one edge of that cycle, that is, detach the corresponding piece from that hinge. Each removal leaves the pieces unchanged and only drops a hinge, so the result refines the original figure, and the process stops because the incidence graph is finite.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md); a refining map sends the pieces of the finer figure isometrically into the pieces of the coarser one, respecting the hinge order and the noncrossing conditions, and carries planar configurations along.

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §4.2, the second paragraph of the proof of Theorem 12 (the refinement called $H$ there), with §2.1 for tree-like figures.
