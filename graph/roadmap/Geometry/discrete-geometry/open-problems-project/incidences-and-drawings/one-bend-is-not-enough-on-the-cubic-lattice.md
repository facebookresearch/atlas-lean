# One bend per edge is not enough, and regular graphs decide the two-bend question

Consider [orthogonal point-drawings](orthogonal-point-drawings-on-the-cubic-lattice.md) of finite simple graphs on the cubic lattice.

1. Let $G$ be a nonempty graph in which every vertex has degree $6$, for example the complete graph with seven vertices. In every orthogonal point-drawing of $G$ at least three edges have two or more bends.
2. For every integer $b \ge 0$ the following two statements are equivalent.
    - Every finite simple graph of maximum degree at most $6$ has an orthogonal point-drawing in which every edge has at most $b$ bends.
    - Every connected finite simple graph in which all vertices have degree $6$ has such a drawing.

So the number two in the [question on two-bend drawings](two-bend-drawings-on-the-cubic-lattice.md) cannot be replaced by one, and it is enough to answer the question for connected $6$-regular graphs.

## Depends on

- [Orthogonal point-drawings on the cubic lattice](orthogonal-point-drawings-on-the-cubic-lattice.md)

## Proof depends on

- [Orthogonal point-drawings on the cubic lattice](orthogonal-point-drawings-on-the-cubic-lattice.md), for the directions at a vertex, subgraphs and disjoint unions
- [The outward edge at an extreme vertex of an orthogonal drawing has at least two bends](the-outward-edge-at-an-extreme-vertex.md), for item 1
- [A finite graph of maximum degree at most k is an induced subgraph of a k-regular graph](../../../../GraphTheory/extremal-graph-theory/regular-subgraphs/bounded-degree-graphs-are-induced-subgraphs-of-regular-graphs.md), with $k=6$, for item 2

## Expansion

The edge that leaves an extreme vertex of the drawing in the outward direction, and the embedding of a graph of maximum degree $6$ in a regular one, have pages, listed above. It remains to compare the proof of item 1 with the argument in D. R. Wood, *Lower bounds for the number of bends in three-dimensional orthogonal graph drawings* (Journal of Graph Algorithms and Applications 7, 2003), Section 1, p. 34, and Case 2 of the proof of Theorem 9, pp. 52–53, with Figure 20 (not read; unverified).

## Sources

- D. R. Wood, *Lower bounds for the number of bends in three-dimensional orthogonal graph drawings*, Journal of Graph Algorithms and Applications 7 (2003), no. 1, 33–77, [doi:10.7155/jgaa.00060](https://doi.org/10.7155/jgaa.00060), Section 1, p. 34, and Case 2 of the proof of Theorem 9, pp. 52–53, with Figure 20 (not read; unverified), for the argument behind item 1, in the terms of that paper: every direction has an extremal port, and an edge that leaves through an extremal port has at least two bends.
- The same paper, Theorem 3, p. 47 (not read; unverified), for the fact that one bend per edge is not enough: every drawing of the complete graph with five vertices has an edge with at least two bends. [The Open Problems Project, problem 46](https://topp.openproblem.net/p46), Partial and Related Results (not read; unverified), records this fact, too.
- The bound of three edges for every nonempty graph in which all vertices have degree $6$, and item 2, are derived here.
