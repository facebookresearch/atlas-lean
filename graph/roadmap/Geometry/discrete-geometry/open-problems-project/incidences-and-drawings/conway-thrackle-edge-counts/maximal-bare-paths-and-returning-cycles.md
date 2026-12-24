# Maximal bare paths and returning cycles

In a finite simple graph $G$, call a vertex of degree at least three a branch vertex. A **maximal bare path** is one of the following subgraphs:

- A path of positive length between distinct branch vertices, with all internal vertices of degree two in $G$.
- A cycle with exactly one branch vertex and every other vertex of degree two in $G$. This is a return to that branch vertex, which counts as both ends.

A path has no repeated vertices. A cycle is traced by a closed walk of length at least three with no repetition except its initial vertex at the end. Length counts edges. The subgraph, not its direction of traversal, identifies a maximal bare path. Different paths between the same ends are kept separately.

## Depends on

- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Degree of a vertex](../../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md)

## Sources

- Michael Missethan, [*Global and local properties of random planar graphs*](https://repository.tugraz.at/publications/marc21/4rqnq-y1205/files/75136.pdf?preview=0#page=47), doctoral thesis, Graz University of Technology, February 2022, §1.4.1, pp. 15–16 and §2.2.3, p. 35, for the endpoints, internal degrees, returns and parallel edges of the kernel.
