# A connected graph in which every vertex has degree two is a Hamiltonian cycle

Let $H$ be a connected simple graph on a finite vertex set in which every vertex has degree $2$. Then for every vertex $v$ of $H$ there is a closed walk $p$ in $H$ from $v$ to $v$ that is a [Hamiltonian cycle](hamiltonian-cycle-of-a-finite-graph.md) of $H$.

## Depends on

- [Hamiltonian cycle of a finite simple graph](hamiltonian-cycle-of-a-finite-graph.md)

## Sources

- [`SimpleCycle.cycle_at_of_connected_two`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CappedDuality.lean#L187-L188): the statement.
