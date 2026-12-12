# Three-vertex-connected finite simple graph

Let $G$ be a simple graph on a finite vertex set $V$. The graph $G$ is **three-vertex-connected** when $|V|\ge 4$ and, for every set $S\subseteq V$ with $|S|\le 2$, the subgraph of $G$ induced on $V\setminus S$ is connected, meaning that it has a vertex and any two of its vertices are joined by a walk in it.

## Sources

- [`ThreeVertexConnected`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BarnetteHamiltonian.lean#L32-L35): the definition in the source's Lean statement of the theorem, stated there as "deleting any set of at most two vertices leaves a connected graph of order at least two".
- Paper, Section 1: "It is 3-vertex-connected if it has at least four vertices and deleting any set of at most two vertices leaves it connected." The unrefereed preprint is [Paired states and Hamiltonian cycles in cubic bipartite planar graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf).
