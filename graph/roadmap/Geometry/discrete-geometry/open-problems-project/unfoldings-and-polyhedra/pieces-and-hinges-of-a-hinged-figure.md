# Pieces and hinges of a hinged figure

A hinged figure has finitely many pieces, each a simple oriented polygonal region, and finitely many hinges. A hinge specifies a nonempty cyclic list of vertices, at most one from each piece. No vertex belongs to two hinges. Each piece is the compact region, with nonempty interior, whose boundary is its simple polygon (at least three vertices, no two consecutive vertices equal, consecutive edges meeting only at their common vertex and other edges disjoint). Identifying the vertices in each list must give a connected figure, in the combinatorial sense below. The list records the order in which the incident pieces are to meet counterclockwise; it does not locate them in the plane.

The **incidence graph** has one vertex for each piece and one for each hinge. An edge joins a piece to a hinge exactly when one of its vertices belongs to that hinge. A hinged figure is required to have a connected incidence graph. It need not be a tree; when it is a path, the figure is called _chain-like_.

## Sources

- Abbott et al., [*Hinged Dissections Exist*](https://erikdemaine.org/papers/HingedDissections_DCG/), *Discrete & Computational Geometry* **47** (2012), §2.1, “Hinged Figures.”
