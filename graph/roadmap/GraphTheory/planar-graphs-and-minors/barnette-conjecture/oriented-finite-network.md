# Oriented finite network

An **oriented finite network** $N$ consists of a finite set $V$ of vertices, a finite set $E$ of edges and two maps $\mathrm{tail},\mathrm{head}\colon E\to V$. Loops ($\mathrm{tail}\,e=\mathrm{head}\,e$) and several edges with the same ends are allowed. For such a network:

- the **underlying graph** $\Gamma(N)$ is the simple graph on $V$ in which $v$ and $w$ are adjacent when $v\ne w$ and some edge $e$ has $\{\mathrm{tail}\,e,\mathrm{head}\,e\}=\{v,w\}$;
- the **star** of a vertex $v$ is the set of edges $e$ with $\mathrm{tail}\,e=v$ or $\mathrm{head}\,e=v$;
- $N$ is **simple** when no edge is a loop and the map $e\mapsto\{\mathrm{tail}\,e,\mathrm{head}\,e\}$ is injective;
- for a set $K$ and a map $j\colon K\to E$, the **restriction** of $N$ along $j$ is the network with vertex set $V$ and edge set $K$ whose tail and head maps are $\mathrm{tail}\circ j$ and $\mathrm{head}\circ j$. The restriction to a subset $S\subseteq E$ is the restriction along the inclusion $S\to E$;
- for a simple graph $G$ on $V$, a network with vertex set $V$ whose edge set is the set of edges of $G$ **realizes** $G$ when $\{\mathrm{tail}\,e,\mathrm{head}\,e\}=e$ for every edge $e$ of $G$.

## Sources

- [`Network` and `Network.graph`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Network.lean#L9-L21): the two maps and the underlying graph.
- [`Network.Incident`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CutSpaces.lean#L166) and [`Network.star`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/FlowCircuits.lean#L134): the star of a vertex.
- [`Network.Simple`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CutSpaces.lean#L95-L97): no loops, and the end pairs of distinct edges differ.
- [`Network.restrict`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Quotients.lean#L37-L38): the restriction along a map of edge sets.
- [`Network.Realizes`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ExactDual.lean#L12-L13): a network realizing a simple graph.
