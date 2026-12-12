# Cuts and three-edge-connected networks

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$. For $A\subseteq V$, the **cut** $\partial A$ is the set of edges with exactly one end in $A$: the edges $e$ with $\mathrm{tail}\,e\in A$ and $\mathrm{head}\,e\notin A$, or $\mathrm{head}\,e\in A$ and $\mathrm{tail}\,e\notin A$.

The network $N$ is **three-edge-connected** when $|\partial A|\ge 3$ for every $A\subseteq V$ such that both $A$ and $V\setminus A$ are nonempty. It has **only trivial three-edge cuts** when every $A\subseteq V$ with $|\partial A|=3$ has $|A|=1$ or $|V\setminus A|=1$.

## Depends on

- [Oriented finite network](oriented-finite-network.md)

## Sources

- [`Network.cut`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CutSpaces.lean#L12-L14): the cut of a vertex set.
- [`Network.ThreeEdgeConnected` and `Network.TrivialThreeCuts`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Contraction.lean#L291-L293): the two definitions.
