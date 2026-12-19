# Proper Galvin orientations of line multigraphs

**Definition (McDonald, §2, p. 3).** Let $G$ be a finite loopless multigraph, let $k$ be a positive integer, and choose a proper edge coloring of $G$ with colors in $\{1,\ldots,k\}$. Partition the vertices of $G$ into parts $U$ and $D$, allowing either part to be empty. Each edge of the incidence line multigraph $L(G)$ comes from an endpoint shared by two edges of $G$. Orient it from the lower-colored edge to the higher-colored edge if that endpoint is in $U$, and from the higher-colored edge to the lower-colored edge if it is in $D$.

The resulting Galvin orientation is **proper with respect to $k$** if every induced subdigraph has a kernel and each vertex has at most $k-1$ outgoing arcs, counted with multiplicity.

The parts need not be independent, unlike the bipartition used in [Galvin's bipartite construction](galvin-orientation.md). Properness is enough for $k$-list-edge-colorability by the [kernel lemma](kernel-lemma.md) (McDonald, §1, Lemma 1, p. 2; §2, p. 3).

## Depends on

- [Line multigraph with one edge per shared endpoint](incidence-line-multigraph.md)
- [Kernel-perfect orientations](kernel-perfect-orientations.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, Lemma 1, p. 2, and §2, pp. 3–4 (definition, implication, and comparison with the bipartite construction).
