# Hamiltonian cycle of a finite simple graph

Let $G$ be a simple graph on a finite vertex set $V$. A **Hamiltonian cycle** of $G$ is a closed walk $p$ in $G$, from a vertex $v$ to itself, that is a cycle and passes through every vertex of $G$ exactly once. The graph $G$ **has a Hamiltonian cycle** when some vertex $v$ and some closed walk $p$ from $v$ to $v$ in $G$ form one.

The cycle is a single spanning cycle: a spanning subgraph all of whose vertices have degree two need not be one, since it can be a disjoint union of several cycles.

## Sources

- [`HasHamiltonianCycle`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BarnetteHamiltonian.lean#L37-L39): the definition in the source's Lean statement, "a single spanning cycle, not a possibly disconnected spanning 2-factor", through Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle`.
