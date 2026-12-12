# The complement of a perfect matching of a cubic network is two-regular

Let $N$ be a simple [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$ such that $\Gamma(N)$ is 3-regular, and let $P\subseteq E$ be such that every vertex has exactly one edge of $P$ in its star. Then the underlying graph of the restriction of $N$ to $E\setminus P$ is 2-regular: every vertex has exactly two neighbours in it.

## Depends on

- [Oriented finite network](oriented-finite-network.md)

## Sources

- [`Network.matching_complement_two`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L26-L28): the statement.
