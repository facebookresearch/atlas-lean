# The three shapes of a leafless bicyclic graph

Let $G$ be a finite connected simple graph with one more edge than vertex and no vertex of degree one. Then $G$ has one of the following three shapes:

- Two vertex-disjoint cycles joined by a path of positive length. The path meets each cycle only at the corresponding endpoint.
- Two cycles with exactly one common vertex.
- Three distinct paths with the same two distinct endpoints and no other common vertices. Each path has positive length, and at most one has length one. Equivalently this is the union of two cycles whose intersection is a path of positive length.

In each case the indicated paths and cycles contain all the vertices and edges of $G$. A path here has no repeated vertices; its length is its number of edges. A cycle here is the subgraph traced by a closed walk of length at least three in which only the initial vertex is repeated, at the end.

## Depends on

- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md), taking the subgraph traced by a cycle.

## Proof depends on

The classification uses the degree-sum formula for finite simple graphs and the decomposition into paths through degree-two vertices.

## Expansion

Derived here, not stated by the cited sources: in the classification by Sun, Gao, and Du, no nontrivial tree can be attached to the base in the leafless case, since such a tree has a leaf other than its attachment vertex. For a direct proof, use the degree-sum formula to show that the degree excess over two is two. Record the decomposition into paths with degree-two internal vertices, retaining paths that return to the same branching vertex and distinct paths with the same endpoints.

## Sources

- X. Sun, Y. Gao, and J. Du, [*On symmetric division deg index of unicyclic graphs and bicyclic graphs with given matching number*](https://doi.org/10.3934/math.2021523), *AIMS Mathematics* 6(8) (2021), 9020–9035, §1, p. 9021, the definition of bicyclic graphs, Figure 1, and the classification by attachment of trees to the bases.
- R. Fulek, [*Intersection Patterns of Edges in Topological Graphs*](https://doi.org/10.5075/epfl-thesis-5334), EPFL thesis 5334 (2012), §3, p. 12, Figure 2 and the definition of the three dumbbell types; §3.1, pp. 15–16, for the application to a minimal counterexample.
