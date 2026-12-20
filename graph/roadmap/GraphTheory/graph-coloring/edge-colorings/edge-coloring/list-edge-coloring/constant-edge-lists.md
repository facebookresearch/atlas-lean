# The chromatic index is a lower bound for the list chromatic index

Every finite loopless multigraph $M$ satisfies

$$
\chi'(M) \leq \chi'_\ell(M).
$$

## Proof sketch

Put $k=\chi'_\ell(M)$ and give every edge the same list of $k$ colors. A proper coloring from these lists is an ordinary proper edge coloring with at most $k$ colors. This also covers the empty edge set: the empty coloring needs no colors.

## Depends on

- [Edge-indexed multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Chromatic index of a loopless multigraph](../multigraph-chromatic-index.md)
- [List chromatic index of a loopless multigraph](../multigraph-list-chromatic-index.md)

## Proof depends on

- [List-colorable graphs are colorable](../../../list-colorings-and-choosability/list-coloring/colorable.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, p. 1 (definitions and the inequality).
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §1.1 (edge coloring as line graph coloring and the common-list argument).
