# Line multigraph with one edge per shared endpoint

Let $M$ be a finite loopless multigraph. Its *line multigraph* $L(M)$ has a vertex for each edge of $M$. For distinct edges $e,f$ of $M$, put one edge between the corresponding vertices of $L(M)$ for **each** common endpoint of $e$ and $f$. There are no loops in $L(M)$.

In particular, parallel edges of $M$ give two edges in $L(M)$, one for each common endpoint. The [simple line graph](../../../../paths-cycles-connectivity/eulerian-circuits/line-graph.md) remembers only whether the two edge identities are adjacent; the line multigraph lets us orient their two incidences separately.

## Depends on

- [Edge-indexed multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, p. 2 (Galvin's shared-endpoint convention).
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §1.1 (one line graph edge for each common incidence) and §2.1 (the two edges for a parallel pair).
