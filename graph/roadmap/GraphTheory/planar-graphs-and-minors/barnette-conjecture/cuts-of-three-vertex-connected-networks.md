# Cuts of a three-vertex-connected network have at least three edges

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, such that $|V|\ge 5$ and the underlying graph $\Gamma(N)$ is [three-vertex-connected](three-vertex-connected-graph.md). Then $|\partial A|\ge 3$ for every $A\subseteq V$ such that $A$ and $V\setminus A$ are nonempty. That is, $N$ is [three-edge-connected](three-edge-connected-network.md).

## Depends on

- [Oriented finite network](oriented-finite-network.md)
- [Three-vertex-connected finite simple graph](three-vertex-connected-graph.md)
- [Cuts and three-edge-connected networks](three-edge-connected-network.md)

## Sources

- [`Network.cut_card_three`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CutSpaces.lean#L51-L53): the statement, with its auxiliary [`region_card_le_cut`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CutSpaces.lean#L25) as the step that bounds the size of a side by the size of its cut.
- Paper, proof of Theorem 1.1: "It has no edge cut of size one or two. For otherwise each side of such a cut would have at least three vertices: cubicity and simplicity give at least three crossing edges for a singleton and at least four for two vertices. Deleting the at most two crossing endpoints on one side would leave a nonempty remnant disconnected from the other side, contrary to 3-vertex-connectivity." The unrefereed preprint is [Paired states and Hamiltonian cycles in cubic bipartite planar graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf).
