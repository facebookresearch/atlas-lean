# The list edge coloring conjecture for loopless multigraphs

**Question** (posed as Conjecture A(a) by Borodin, Kostochka and Woodall, 1997, who call it the list colouring conjecture). Does every finite loopless multigraph $M$ satisfy

$$
\chi'_\ell(M)=\chi'(M)?
$$

The lists are on edges, not vertices. Parallel edges are distinct and must receive different colors. The [lower bound](constant-edge-lists.md) holds for all such multigraphs; it is the inequality $\chi'_\ell(M)\leq\chi'(M)$ that is conjectured in general. [Galvin's theorem](galvin-theorem.md) proves it when $M$ is bipartite, not for arbitrary $M$.

## Depends on

- [Edge-indexed multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Chromatic index of a loopless multigraph](../multigraph-chromatic-index.md)
- [List chromatic index of a loopless multigraph](../multigraph-list-chromatic-index.md)

## Remarks

Borodin, Kostochka and Woodall call this the list colouring conjecture. They attribute independent formulations to Vizing, to Gupta, to Albertson and Collins, and to Bollobás and Harris.

## Expansion


Further special cases belong on separate pages that state their graph hypotheses and cite proofs. A result for simple graphs alone would not settle the question for multigraphs with parallel edges.

The [bipartite-plus-bundle case](bipartite-plus-parallel-edges.md) proves equality when a bipartite multigraph is made nonbipartite by adding one edge, or a bundle of parallel edges within the stated multiplicity bound. The [complete-graph obstruction](complete-graph-galvin-obstruction.md) shows that a [proper Galvin orientation](proper-galvin-orientations.md) cannot always certify list edge colorability at the chromatic index. The upper bound $\chi'_\ell(M)\leq\chi'(M)$ for arbitrary finite loopless multigraphs is not settled by these results.

## Sources

- O. V. Borodin, A. V. Kostochka and D. R. Woodall, [List edge and list total colourings of multigraphs](https://doi.org/10.1006/jctb.1997.1780), §1, p. 185, Conjecture A(a) and its attribution; abstract, p. 184 (the bipartite case).
- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, pp. 1–2 (the conjecture with multiple edges and no loops).
- Catalog entry: [Left to Solve, List edge colouring conjecture](https://lefttosolve.com/p/wpc-list-edge-colouring-conjecture).
