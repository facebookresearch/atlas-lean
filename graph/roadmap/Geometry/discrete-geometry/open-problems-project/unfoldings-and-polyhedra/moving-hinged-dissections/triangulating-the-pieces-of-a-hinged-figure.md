# Triangulating the pieces of a hinged figure

Every hinged figure has a refinement whose pieces are triangles hinged at vertices, with at most as many triangles as the total number of vertices of the pieces of the original figure.

Each piece with at least four sides is cut along triangulating diagonals, one at a time: a diagonal $V_1V_i$ of the current piece $V_1V_2\dots V_k$ replaces it by the two pieces $V_1V_2\dots V_i$ and $V_iV_{i+1}\dots V_1$, hinged to each other at $V_1$ — joining any hinge already at $V_1$, with the two pieces consecutive in its cyclic order — and the hinge formerly at $V_i$ attached at the corresponding vertex of one of the two pieces.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md) and [planar configurations](../planar-configurations-of-a-hinged-figure.md); a refining map is surjective, isometric and orientation-preserving on each piece, with the interiors of the pieces not overlapping in their images, preserving the cyclic order at each hinge and creating no topological crossing (Abbott et al., §2.2), and it carries planar configurations along.
- [Simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md).

## Proof depends on

- Refinement is transitive (Abbott et al., §2.2, Lemma 3)
- [Triangulation theorem for simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md)

## Sources

- Abbott, Abel, Charlton, Demaine, Demaine and Kominers, [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), no. 1, 150–186, <https://doi.org/10.1007/s00454-010-9305-9>, read in the authors' version linked from that page, whose numbering these locators follow: §4.2, the first paragraph of the proof of Theorem 12, with Figure 10.
