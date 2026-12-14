# Kernel-perfectness of Galvin's bipartite orientation

Let $M$ be a [loopless multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md) with finitely many edges, parallel edges allowed, whose underlying graph is bipartite with parts $(U,D)$, and let $\varphi$ be a proper edge coloring of $M$ with $k$ colors, that is, a proper coloring of its line graph $L(M)$. [Galvin's orientation](galvin-orientation.md) of $L(M)$ is [kernel-perfect](kernel-perfect-orientations.md): for every $S\subseteq E(M)$, the directed subgraph induced by $S$ has a kernel.

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, p. 3 (Galvin's kernel-perfectness result for a bipartition and a maximum-degree coloring).
- R. Diestel, *Graph Theory*, 6th ed., proof of Theorem 5.4.4, pp. 138–139, <https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf>, which obtains kernels from stable matchings for a simple bipartite graph with an optimal edge colouring; kernel-perfectness for multigraphs and any proper edge coloring is derived here.
- O. V. Borodin, A. V. Kostochka and D. R. Woodall, [List edge and list total colourings of multigraphs](https://doi.org/10.1006/jctb.1997.1780), §2, p. 187, Lemma 1.1 (a matching absorbing any edge subset, for a proper integer edge coloring).
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §1.3, Theorem 1.5 (edge preferences and proposals), and §2.2, Theorem 2.4 and the first proof of Lemma 2.3 (stable matchings as kernels).
