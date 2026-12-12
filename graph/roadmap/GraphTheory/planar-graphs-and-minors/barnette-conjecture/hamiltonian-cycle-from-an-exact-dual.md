# A Hamiltonian cycle from an exact dual

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, and let $D$ be an [exact dual](exact-dual-of-a-network.md) of $N$. Assume that $N$ is simple, that $\Gamma(N)$ is 3-regular and that $N$ is [three-edge-connected](three-edge-connected-network.md). Let $B\subseteq V$ be such that for every edge $e$ exactly one of $\mathrm{tail}\,e$ and $\mathrm{head}\,e$ lies in $B$. Then $\Gamma(N)$ has a [Hamiltonian cycle](hamiltonian-cycle-of-a-finite-graph.md).

## Depends on

- [Oriented finite network](oriented-finite-network.md)
- [Exact dual of a network](exact-dual-of-a-network.md)
- [Cuts and three-edge-connected networks](three-edge-connected-network.md)
- [Hamiltonian cycle of a finite simple graph](hamiltonian-cycle-of-a-finite-graph.md)

## Proof depends on

- [A perfect matching through a prescribed edge with connected complement](connected-complement-perfect-matching.md)
- [The complement of a perfect matching of a cubic network is two-regular](complement-of-a-matching-is-two-regular.md)
- [A connected graph in which every vertex has degree two is a Hamiltonian cycle](connected-two-regular-graph-is-a-cycle.md)

## Sources

- [`Network.Duality.hamiltonian`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Main.lean#L13-L16): the statement.
