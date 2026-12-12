# A perfect matching with connected complement when every three-edge cut is trivial

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, and let $D$ be an [exact dual](exact-dual-of-a-network.md) of $N$. Assume that $N$ is simple, that $\Gamma(N)$ is 3-regular, that $N$ is [three-edge-connected](three-edge-connected-network.md) and that $N$ has only trivial three-edge cuts. Let $B\subseteq V$ be such that for every edge $e$ exactly one of $\mathrm{tail}\,e$ and $\mathrm{head}\,e$ lies in $B$.

Then for every edge $e_0\in E$ there is a set $P\subseteq E$ with $e_0\in P$ such that every vertex has exactly one edge of $P$ in its star and the underlying graph of the restriction of $N$ to $E\setminus P$ is connected.

## Expansion

This node is still to be broken down. A good expansion states and links: the **colored dual** of $N$ and $D$, which records the exact duality, the simplicity of $N$ and of $D$, the 3-regularity of $\Gamma(N)$, the colouring by $B$, and for every vertex $v$ a triangle of $D$ whose edges are the star of $v$, oriented as the source's structure `ColoredDual` requires; its existence from the hypotheses, which the source obtains from the simplicity of the dual of a three-edge-connected network and from the triangular shape of the faces of a cubic network (`Network.make_coloredDual`); and the matching for a colored dual (`Network.irreducible_matching`), for which the source's paper gives the argument with a pair of disjoint states on the black faces of a triangulation without separating triangle (Sections 3 to 6, with Propositions 3.1 and 5.1 and Lemmas 6.1 and 6.2).

## Depends on

- [Oriented finite network](oriented-finite-network.md)
- [Exact dual of a network](exact-dual-of-a-network.md)
- [Cuts and three-edge-connected networks](three-edge-connected-network.md)

## Sources

- [`Network.make_coloredDual`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L101-L103) and [`Network.irreducible_matching`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L109-L112), with [`ColoredDual`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ColoredDual.lean#L13-L22): the two steps whose combination is the statement above, as used in [`matching_strong`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L254-L256).
- Paper, Sections 3 to 6, and Theorem 2.2 for the statement about triangulations that the construction proves when there is no separating triangle. The unrefereed preprint is [Paired states and Hamiltonian cycles in cubic bipartite planar graphs](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026/paper.pdf).
