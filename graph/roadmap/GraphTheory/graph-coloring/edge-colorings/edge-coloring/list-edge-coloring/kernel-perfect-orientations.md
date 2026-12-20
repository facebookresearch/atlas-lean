# Kernel-perfect orientations

An orientation $H$ of a finite loopless multigraph assigns a direction to each edge, including each copy of a parallel edge. A *kernel* of $H$ is a set $K$ of vertices with both of the following properties:

- No arc joins two vertices of $K$.
- Every vertex outside $K$ has an arc **from that vertex into** $K$.

The orientation is *kernel-perfect* if, for every subset $S$ of its vertices, the induced directed multigraph $H[S]$ has a kernel. The kernel may depend on $S$; both the chosen vertices and the absorbing arcs must belong to $H[S]$.

## Depends on

- [Edge-indexed multigraph](../../../../paths-cycles-connectivity/eulerian-circuits/edge-indexed-multigraph.md)

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §1, p. 2, definitions before Lemma 1 (independence, absorption and induced subdigraphs).
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §2.1, definitions and proof of Theorem 2.1 (kernels of induced subgraphs).
