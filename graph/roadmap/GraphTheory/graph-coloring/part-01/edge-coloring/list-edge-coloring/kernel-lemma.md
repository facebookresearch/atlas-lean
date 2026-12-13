# The kernel lemma for list edge coloring

Let $M$ be a finite loopless multigraph and $k$ a positive integer. Suppose its line multigraph $L(M)$ has a kernel-perfect orientation $H$ in which every vertex $e$ has at most $k-1$ outgoing arcs. Then $M$ is $k$-list-edge-colorable: for every assignment of a finite list $S_e$ of at least $k$ colors to each edge $e$, there is a proper edge coloring $c$ with $c(e)\in S_e$ for every $e$.

## Proof sketch

Keep the number of colors in each remaining list strictly larger than the corresponding outdegree. Choose a color appearing in some list, and take a kernel in the subdigraph induced by the edges whose lists contain it. Color this kernel with the chosen color: its edges are pairwise nonincident in $M$. Remove the colored edges and erase the color from the remaining lists. Every edge that loses a color also loses an outgoing arc into the kernel, so the strict inequality persists. The kernel of a nonempty induced subdigraph cannot be empty; repetition therefore colors all edges.

## Depends on

- [Line multigraph with one edge per shared endpoint](incidence-line-multigraph.md)
- [Kernel-perfect orientations](kernel-perfect-orientations.md)
- [List chromatic index of a loopless multigraph](../multigraph-list-chromatic-index.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, p. 2, Lemma 1 (Bondy, Boppana and Siegel).
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §2.1, Theorem 2.1 and its induction on the remaining vertices.
