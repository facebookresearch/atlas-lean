# Galvin's orientation for a bipartite multigraph

Let $M$ be a finite multigraph with a bipartition $(U,D)$: each edge has one endpoint in $U$ and one in $D$. Fix a proper edge coloring $\varphi$ with colors in $\{1,\ldots,k\}$. Galvin's orientation of the line multigraph $L(M)$ directs each edge according to the common endpoint it represents. For two incident edges $e,f$ with $\varphi(e)<\varphi(f)$, the rule is:

- At an endpoint in $U$, direct the line edge $e\to f$ (toward the higher color).
- At an endpoint in $D$, direct the line edge $f\to e$ (toward the lower color).

If $e$ and $f$ are parallel, both rules apply, to different line edges. The result has one arc in each direction between $e$ and $f$.

## Depends on

- [Line multigraph with one edge per shared endpoint](incidence-line-multigraph.md)
- [Proper edge colouring of a multigraph](../is-proper-edge-coloring-2.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, p. 3 (the up/down rule, specialized here to a bipartition).
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, [List edge and list total colourings of multigraphs](https://doi.org/10.1006/jctb.1997.1780), §2, p. 187, the relation “sees” before Lemma 1.1 (including parallel edges; the two sides have interchangeable names).
