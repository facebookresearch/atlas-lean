# A perfect matching through a prescribed edge with connected complement

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, and let $D$ be an [exact dual](exact-dual-of-a-network.md) of $N$. Assume that $N$ is simple, that its underlying graph $\Gamma(N)$ is 3-regular (every vertex has exactly three neighbours) and that $N$ is [three-edge-connected](three-edge-connected-network.md). Let $B\subseteq V$ be a set of vertices such that for every edge $e$ exactly one of $\mathrm{tail}\,e$ and $\mathrm{head}\,e$ lies in $B$.

Then for every edge $e_0\in E$ there is a set $P\subseteq E$ of edges with $e_0\in P$ such that

1. every vertex has exactly one edge of $P$ in its star, and
2. the underlying graph of the restriction of $N$ to the edges $E\setminus P$ is connected.

## Depends on

- [Oriented finite network](oriented-finite-network.md)
- [Exact dual of a network](exact-dual-of-a-network.md)
- [Cuts and three-edge-connected networks](three-edge-connected-network.md)

## Proof depends on

- [Cap of a network at a vertex set](cap-of-a-network.md)
- [Capping a three-edge cut](capping-a-three-edge-cut.md)
- [Gluing perfect matchings across a three-edge cut](gluing-matchings-across-a-three-edge-cut.md)
- [A perfect matching with connected complement when every three-edge cut is trivial](matching-without-nontrivial-three-cuts.md)

## Sources

- [`Network.Duality.connected_complement_matching`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L294-L298): the statement. The proof is the strong induction on the number of vertices in [`matching_strong`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L244-L290), which splits on whether every three-edge cut of $N$ is trivial.
- Paper, Corollary 7.1, whose proof prescribes the edge $e_0$ in Theorem 2.2 and reads the Hamiltonian cycle off the complementary dual edges: "For every graph $G$ satisfying Theorem 1.1 and every edge $e\in E(G)$, there is a Hamiltonian cycle of $G$ avoiding $e$." The unrefereed preprint is [Paired states and Hamiltonian cycles in cubic bipartite planar graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf).
