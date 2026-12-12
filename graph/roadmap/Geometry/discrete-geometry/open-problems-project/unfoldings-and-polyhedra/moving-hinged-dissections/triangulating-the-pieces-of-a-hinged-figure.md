# Triangulating the pieces of a hinged figure

Every hinged figure has a refinement whose pieces are triangles hinged at vertices, with at most as many triangles as the total number of vertices of the pieces of the original figure.

Each piece with at least four sides is cut along triangulating diagonals, one at a time: a diagonal $V_1V_i$ of the current piece $V_1V_2\dots V_k$ replaces it by the two pieces $V_1V_2\dots V_i$ and $V_iV_{i+1}\dots V_1$, hinged to each other at $V_1$, with the hinge formerly at $V_i$ attached at the corresponding point of whichever of the two pieces carries it.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md); a refining map sends the pieces of the finer figure isometrically into the pieces of the coarser one, respecting the hinge order and the noncrossing conditions, and carries planar configurations along.
- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md).

## Proof depends on

- [Triangulation theorem for simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md)

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §4.2, the first paragraph of the proof of Theorem 12, with Figure 10.
