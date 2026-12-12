# Cap of a network at a vertex set

Let $N$ be an [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, and let $A\subseteq V$. The **region edges** of $A$ are the edges with at least one end in $A$. The **cap** of $N$ at $A$ is the oriented finite network with

- vertex set $A\sqcup\{*\}$, one new vertex $*$ besides the elements of $A$;
- edge set the region edges of $A$;
- for each region edge $e$, the tail of $e$ is $\mathrm{tail}_N\,e$ if $\mathrm{tail}_N\,e\in A$ and $*$ otherwise, and the head is defined in the same way from $\mathrm{head}_N\,e$.

It is the network obtained by contracting $V\setminus A$ to the single vertex $*$ and deleting the edges that have both ends in $V\setminus A$.

## Depends on

- [Oriented finite network](oriented-finite-network.md)

## Sources

- [`Network.regionEdges`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/DiskRegions.lean#L13-L14), [`Network.capMap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L126) and [`Network.cap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L149-L150): the cap is the network obtained from the vertex map that sends $v\in A$ to itself and every other vertex to $*$, restricted to the region edges.
