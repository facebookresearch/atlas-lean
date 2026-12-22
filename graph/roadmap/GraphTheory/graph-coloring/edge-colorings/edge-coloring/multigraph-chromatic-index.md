# Chromatic index of a loopless multigraph

Let $M$ be an [edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) with vertex type $V$ and a finite edge type $E$; $M$ has no loops, and distinct edges may join the same two vertices. For a natural number $k$, a *proper edge colouring of $M$ with $k$ colours* is a map $c \colon E \to \{0, 1, \dots, k-1\}$ such that $c(e) \ne c(f)$ whenever $e$ and $f$ are adjacent in the [line graph](../../../paths-cycles-connectivity/eulerian-circuits/line-graph.md) of $M$, that is, whenever $e \ne f$ and some vertex is an endpoint of both; parallel edges thus get distinct colours. The *chromatic index* $\chi'(M)$ is the least $k$ for which $M$ has a proper edge colouring with $k$ colours (such $k$ exist, for instance $k = |E|$), with the convention $\chi'(M) = 0$ when $E$ is empty.

## Expansion

Statement prerequisites:

- [Edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Line graph of an edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/line-graph.md)

## Sources

- Reinhard Diestel, *Graph Theory*, 6th ed., [Chapter 5, p. 124](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=2), identifies edge colouring with vertex colouring of the line graph for simple graphs. The finite-edge bound and the empty-edge characterization are proved here.
- G. Chen, G. Jing and W. Zang, "Proof of the Goldberg–Seymour conjecture on edge–colorings of multigraphs", *Journal of Combinatorial Optimization* 50(3), article 23, 2025, doi:10.1007/s10878-025-01348-6: Section 1, first paragraph, and Section 2.1, "Terminology and notation" (proper edge colorings of a multigraph and the chromatic index as the minimum number of colors).
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring", arXiv:1508.01820v1, 2015: Section 1, p. 1 (multiple edges allowed, no loops; $k$-edge-colourings and the chromatic index $\chi'(G)$ as the least such $k$).
