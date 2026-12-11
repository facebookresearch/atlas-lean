# Pieces and hinges of a hinged figure

A hinged figure has finitely many pieces, each a simple oriented polygonal region, and finitely many hinges. A hinge specifies a nonempty cyclic list of vertices, at most one from each piece. No vertex belongs to two hinges. Identifying the vertices in each list must give a connected space. The list records the order in which the incident pieces are to meet counterclockwise; it does not locate them in the plane.

The **incidence graph** has one vertex for each piece and one for each hinge. An edge joins a piece to a hinge exactly when one of its vertices belongs to that hinge. The graph is connected. It need not be a tree; when it is a path, the figure is called _chain-like_.

## Expansion

Statement prerequisites:

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md): each piece includes the region bounded by its polygon.

Proof prerequisites:

The incidence description is a definition. Its graph is connected because a separation of the graph would separate the pieces into two groups with no identified vertices between them.

## Sources

- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), §2.1, “Hinged Figures.”
