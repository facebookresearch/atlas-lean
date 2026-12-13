# Isolated tetrahedralizations in a nontrivial fixed-vertex flip graph

**Question as posed (TOPP 28).** Let $A\subset\mathbb R^3$ be a finite set with three-dimensional convex hull and no four points coplanar. Consider the [geometric flip graph](fixed-vertex-tetrahedral-flip-connectivity.md) of tetrahedralizations of $\operatorname{conv}(A)$ using exactly $A$, with edges given by geometric 2-to-3 and 3-to-2 flips. Can this graph have more than one node and contain a node with no neighbor?

As recorded in The Open Problems Project, Problem 28 ("It is not even known whether the flip graph might contain an isolated node."), which lists the problem as open (entry last revised 22 December 2008; read 9 December 2026).

The condition on the number of nodes matters: a tetrahedralization that is the only node would have no neighbor, but it would not witness a disconnected graph. A witness here must supply a second tetrahedralization of the same point set, as well as show that no allowed flip leaves the proposed isolated node. Showing that certain flips are geometrically invalid, or that there is no flip in a particular direction, does not by itself exclude all flips in the undirected graph.

## Depends on

- [General position of affine points](../../../../part-01/convex-and-general-position-of-point-sets/is-general-position.md), for the no-four-coplanar hypothesis.
- [Connectivity of the fixed-vertex tetrahedral flip graph](fixed-vertex-tetrahedral-flip-connectivity.md), for the graph, not a claim of connectivity.
- [Five-point circuits and fixed-vertex tetrahedral flips](five-point-circuits-for-tetrahedral-flips.md), to distinguish a geometrically supported move from an abstract change of incidences.

## Proof depends on

The isolated-node question does not assume an answer.

## Expansion

Keep the coordinates, convex hull, and full vertex set fixed when testing a proposed isolated node. A lack of moves in an abstract tetrahedral complex does not give a geometric example without a realization satisfying these conditions.

## Sources

- [The Open Problems Project, problem 28](https://topp.openproblem.net/p28), the question about isolated nodes in the geometric three-dimensional graph.
