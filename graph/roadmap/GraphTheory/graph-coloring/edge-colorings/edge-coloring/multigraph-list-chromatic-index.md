# List chromatic index of a loopless multigraph

Let $M$ be an [edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) with vertex type $V$ and a finite edge type $E$; $M$ has no loops and may have parallel edges. The *list chromatic index* $\chi'_\ell(M)$ is the least natural number $k$ such that the [line graph](../../../paths-cycles-connectivity/eulerian-circuits/line-graph.md) of $M$ is [$k$-list-colorable](../../list-colorings-and-choosability/list-coloring/is-list-colorable.md): for every set $C$ of colours and every assignment of a finite list $L(e) \subseteq C$ of at least $k$ colours to each edge $e$, there is a map $c \colon E \to C$ with $c(e) \in L(e)$ for every edge $e$ and $c(e) \ne c(f)$ whenever $e \ne f$ and some vertex is an endpoint of both, so that parallel edges get distinct colours. Such $k$ exist (for instance $k = |E|$), and by convention $\chi'_\ell(M) = 0$ when $E$ is empty.

## Depends on

- [Edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Line graph of an edge-indexed multigraph](../../../paths-cycles-connectivity/eulerian-circuits/line-graph.md)
- [List colorability](../../list-colorings-and-choosability/list-coloring/is-list-colorable.md)

## Proof depends on

None.

## Sources

- O. V. Borodin, A. V. Kostochka and D. R. Woodall, "List edge and list total colourings of multigraphs", *Journal of Combinatorial Theory, Series B* 71(2):184–204, 1997, doi:10.1006/jctb.1997.1780: Section 1, p. 185 (the list edge chromatic number, or list chromatic index, $\chi'_{\mathrm{list}}(G)$ of a multigraph $G$).
- J. McDonald, "On Galvin orientations of line graphs and list-edge-colouring", arXiv:1508.01820v1, 2015: Section 1, p. 1 (multiple edges allowed, no loops; $k$-list-edge-colourability for lists $S_e$ with $|S_e| \ge k$, and the list chromatic index $\chi'_l(G)$ as the least such $k$).
