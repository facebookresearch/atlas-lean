# Deleting a triangle edge from a thrackle

If a finite simple graph with a topological thrackle drawing contains a triangle, deleting any one edge of that triangle from the drawing, while keeping all vertices, gives a triangle-free thrackle drawing.

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): the deleted edge belongs to a cycle subgraph of length three.

## Proof depends on

- [A thrackle has at most one triangle](thrackle-cycle-lemmas/fulek-pach-at-most-one-triangle.md): removal of one edge of that triangle destroys it, and there is no other triangle.

## Proof outline

Keep the original vertex points and all arcs except the removed edge. The remaining arcs retain their one-meeting condition. Fulek and Pach use the resulting triangle-free thrackle in the proof of Theorem 1.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §1, p. 160, and §3, proof of Theorem 1, p. 163.
