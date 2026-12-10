# Galvin's list edge coloring theorem

For every finite bipartite loopless multigraph $M$, with parallel edges allowed, the list chromatic index, the chromatic index and the maximum degree agree:

$$
\chi'_\ell(M)=\chi'(M)=\Delta(M).
$$

In particular, each edge may have its own list of $\Delta(M)$ colors; the lists need not agree, even for parallel edges.

## Proof sketch

If there are no edges, all three numbers are zero. Otherwise, choose a bipartition. König's edge coloring theorem gives an ordinary proper coloring with $\Delta(M)$ colors. Its Galvin orientation is kernel-perfect and has outdegree at most $\Delta(M)-1$, so the kernel lemma gives a coloring from arbitrary lists of size at least $\Delta(M)$. For the reverse bounds, constant edge lists give $\chi'(M)\leq\chi'_\ell(M)$, and the edges at a vertex of maximum degree need $\Delta(M)$ distinct colors.

## Depends on

- [Edge-indexed multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)
- [Chromatic index of a loopless multigraph](../multigraph-chromatic-index.md)
- [List chromatic index of a loopless multigraph](../multigraph-list-chromatic-index.md)
- [Maximum degree of a multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/max-degree.md)

## Proof depends on

- [König's edge coloring theorem for bounded-degree bipartite multigraphs](../k-nig-s-edge-coloring-theorem-for-bounde.md)
- [Outdegrees in Galvin's bipartite orientation](galvin-outdegrees.md)
- [Kernel-perfectness of Galvin's bipartite orientation](galvin-kernel-perfectness.md)
- [The kernel lemma for list edge coloring](kernel-lemma.md)
- [The chromatic index is a lower bound for the list chromatic index](constant-edge-lists.md)

## Sources

- F. Galvin, [The list chromatic index of a bipartite multigraph](https://doi.org/10.1006/jctb.1995.1011), *Journal of Combinatorial Theory, Series B* 63 (1995), 153–158, abstract (the three-way equality).
- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, pp. 1–2 (inequalities and Lemma 1), and §2, p. 3 (the bipartite proof).
