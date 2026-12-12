# Refining a hinged figure into an open chain of obtuse triangles

Every hinged figure with simple oriented polygonal pieces has a refinement consisting of an open chain of similarly oriented strictly obtuse triangles, hinged at their acute vertices. The number of triangles is at most three times the sum of the vertex counts of the original pieces. Refinement preserves the ability to realize every planar configuration of the original figure; it does not require a continuous motion of the original pieces into the smaller pieces.

## Depends on

- [Pieces and hinges of a hinged figure](../pieces-and-hinges-of-a-hinged-figure.md), its incidence graph, and the definition of a refining map in Abbott et al., §2.2.
- [Planar configurations](../planar-configurations-of-a-hinged-figure.md): refining maps induce placements of the finer pieces by composition (Lemma 2).

## Proof depends on

- [Triangulation theorem for simple polygons](../../../../../ComputerScience/computational-geometry-and-graphics/planar-and-combinatorial-geometry/polygons-and-triangulations/part-03/triangulation-theorem-for-simple-polygons.md) and removing edges from cycles of a connected graph until it is a tree.
- The triangle incenter angle identity: if $I$ is the incenter of $ABC$, then $\angle BIC = 90^\circ + \angle A/2$, and likewise after cyclically permuting the vertices.
- The boundary traversal of a treelike hinged figure and the refinement construction of Abbott et al., Theorem 12 and Figure 10.

First triangulate each piece, adding hinges at vertices of the cuts. Remove incidence edges on cycles to leave a treelike figure of triangles. Split each triangle by joining its incenter to all three vertices; each of the three resulting triangles is strictly obtuse at the incenter. Visit their bases in the order of the treelike figure's boundary traversal. The construction hinges them at their base endpoints in this order, forming an open chain with their obtuse vertices on the same side of the oriented bases. The angle condition puts each hinge endpoint at an acute vertex. There are at most as many triangles before the incenter splits as there are vertices counted piece by piece, and each then contributes three.

## Sources

- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), §2.1–2.2 and §4.2, Theorem 12 and Figure 10.
