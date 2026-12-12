# Kernel-perfectness of Galvin's bipartite orientation

Let $M$ be a finite bipartite loopless multigraph with a specified bipartition $(U,D)$ and a proper edge coloring $\varphi$ with colors in $\{1,\ldots,k\}$. Galvin's orientation of $L(M)$ is kernel-perfect: for every $S\subseteq E(M)$, the directed subgraph induced by $S$ has a kernel.

## Proof sketch

Work with just the edges in $S$. Rank the incident edges at each vertex in $U$ from highest color to lowest, and at each vertex in $D$ from lowest to highest. Make proposals along individual edges: an unmatched vertex in $U$ proposes its most preferred edge not yet tried, and a vertex in $D$ keeps its preferred proposal, rejecting any other. Stop when no unmatched proposer has an untried edge. There are only finitely many edges to try.

The edges held at the end form a matching. If an unheld edge was never proposed, its endpoint in $U$ holds an edge it prefers. If it was proposed, its endpoint in $D$ rejected it, immediately or later, and holds an edge it prefers. In either case the unheld edge has an arc to a held edge. Thus the matching is a kernel of the subdigraph on $S$. The proposals distinguish parallel edges, even when their endpoints agree.

## Depends on

- [Galvin's orientation for a bipartite multigraph](galvin-orientation.md)
- [Kernel-perfect orientations](kernel-perfect-orientations.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, p. 3 (Galvin's kernel-perfectness result for a bipartition and a maximum-degree coloring).
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, [List edge and list total colourings of multigraphs](https://doi.org/10.1006/jctb.1997.1780), §2, p. 187, Lemma 1.1 (a matching absorbing any edge subset, for a proper integer edge coloring).
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §1.3, Theorem 1.5 (edge preferences and proposals), and §2.2, Theorem 2.4 and the first proof of Lemma 2.3 (stable matchings as kernels).
