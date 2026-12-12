# List chromatic index of a loopless multigraph

For an edge-indexed multigraph with
finitely many edges, the list chromatic index is the least natural number `k` for which its
line graph is `k`-list-colorable. Such a number exists: lists of at least `Nat.card E` colours
suffice. The index is zero when the edge type is empty.

`IsChoiceNumber` specifies this leastness using `IsListColorable`: every assignment of finite
lists of at least `k` colours admits a proper colouring from those lists. Vertices of the line
graph are edge identities, so distinct edges sharing an endpoint, including parallel edges,
receive distinct colours. Looplessness is part of `EdgeIndexedMultigraph`; the vertex type
need not be finite.

## Sources

- Fred Galvin, *The List Chromatic Index of a Bipartite Multigraph*, [abstract, p. 153](https://www.sciencedirect.com/science/article/pii/S0095895685710118), defines the list chromatic index for multigraphs using a prescribed list at each edge.
- Reinhard Diestel, *Graph Theory*, 6th ed., [§5.4, p. 134](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=12), defines the list index via the line graph for simple graphs.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings of multigraphs", Journal of Combinatorial Theory, Series B 71(2):184–204 (1997), Section 1, p. 185, doi:10.1006/jctb.1997.1780.
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring", arXiv:1508.01820v1 (2015), Section 1, p. 1.
