# A vertex-minimal counterexample is 2-connected

Let $G$ be a triangle-free finite simple graph with a topological thrackle drawing, $n>3$ vertices and $m>1.3984(n-1)$ edges. Assume no triangle-free finite simple graph with a topological thrackle drawing and between $4$ and $n-1$ vertices violates the same bound. Then $G$ is $2$-vertex-connected.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md): triangle-freeness.
- [$k$-vertex-connected graph](../../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/vertex-connectivity/is-vertex-connected.md), with $k=2$.

## Proof depends on

- [Subgraphs inherit topological thrackle drawings](subgraphs-inherit-thrackle-drawings.md): the pieces of a separation retain the drawing, while triangle-freeness is also inherited by subgraphs.
- [Edge bound across a one-vertex separation](edge-bound-across-one-vertex-separation.md): a graph that is not $2$-vertex-connected splits into two smaller pieces whose edge bounds combine to the bound for $G$.
- [Mantel's theorem from Goodman's bound](../../../../../GraphTheory/extremal-graph-theory/triangle-density-and-flag-algebras/four-mul-card-edge-finset-le-sq-of-cliqu.md): pieces on two or three vertices satisfy the bound; larger proper pieces are covered by the minimality hypothesis.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, opening paragraph of the proof of Lemma 2, p. 162.
