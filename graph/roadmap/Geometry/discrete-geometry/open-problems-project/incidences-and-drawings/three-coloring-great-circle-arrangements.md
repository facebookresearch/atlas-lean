# Three-coloring great-circle arrangements

**Question as posed (TOPP 44).** Draw finitely many distinct great circles on a sphere with no triple concurrence. Their consecutive crossing points along each circle form edges. Is this arrangement graph always vertex-three-colorable? TOPP also poses the corresponding question about three colors on the faces of a zonohedral map.

The page takes the question for the circles. Let $\mathcal C$ be a finite set of distinct great circles on a sphere such that no point lies on three of them. The *arrangement graph* of $\mathcal C$ is a [simple graph](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md). Its vertices are the points that lie on two circles of $\mathcal C$, which are the vertices of the [arrangement](murty-s-magic-configurations/weighted-great-circle-arrangements/great-circle-arrangements.md). Two different vertices are adjacent when an edge of the arrangement joins them, that is, when they are consecutive vertices on one of the circles. The question asks whether, for every such $\mathcal C$, the arrangement graph has a [proper vertex coloring](../../../../GraphTheory/graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md) with three colors.

The coloring is of the crossing points, not of the regions. Fewer than two circles give no vertices, and two circles give two adjacent vertices, which four arcs join. So only three or more circles matter.

## Depends on

- [Spherical great-circle arrangements](murty-s-magic-configurations/weighted-great-circle-arrangements/great-circle-arrangements.md): the vertices of the arrangement graph, and the edges that make them adjacent.
- [An irreflexive symmetric relation](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [A coloring as a homomorphism to a complete graph](../../../../GraphTheory/graph-coloring/proper-vertex-colorings-of-simple-graphs/a-coloring-as-a-homomorphism-to-a-complete-graph.md): proper vertex colorings.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 44](https://topp.openproblem.net/p44).
