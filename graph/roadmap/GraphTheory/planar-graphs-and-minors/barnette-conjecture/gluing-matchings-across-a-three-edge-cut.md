# Gluing perfect matchings across a three-edge cut

Let $N$ be a simple [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, such that $\Gamma(N)$ is 3-regular and $N$ is [three-edge-connected](three-edge-connected-network.md). Let $A\subseteq V$ satisfy $|\partial A|=3$, $|A|\ge2$ and $|V\setminus A|\ge2$. Write $R(A)$ and $R(V\setminus A)$ for the region edges of $A$ and of $V\setminus A$; the cut $\partial A$ lies in both. In a network, a set $P$ of edges is a **perfect matching** when every vertex has exactly one edge of $P$ in its star. Let $N_A$ and $N_{V\setminus A}$ be the [caps](cap-of-a-network.md) of $N$ at $A$ and at $V\setminus A$.

1. If $P\subseteq R(A)$ is a perfect matching of $N_A$, then $P$ contains exactly one edge of $\partial A$.
2. Let $P\subseteq R(A)$ be a perfect matching of $N_A$ and $Q\subseteq R(V\setminus A)$ a perfect matching of $N_{V\setminus A}$, such that for every $e\in\partial A$ we have $e\in P$ if and only if $e\in Q$. Then $P\cup Q$ is a perfect matching of $N$.
3. In the situation of item 2, suppose also that the underlying graph of the restriction of $N_A$ to $R(A)\setminus P$ and the underlying graph of the restriction of $N_{V\setminus A}$ to $R(V\setminus A)\setminus Q$ are connected. Then the underlying graph of the restriction of $N$ to $E\setminus(P\cup Q)$ is connected.

## Depends on

- [Oriented finite network](oriented-finite-network.md)
- [Cuts and three-edge-connected networks](three-edge-connected-network.md)
- [Cap of a network at a vertex set](cap-of-a-network.md)

## Sources

- [`Network.cap_matching_boundary`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L51-L54): item 1.
- [`Network.cap_glue_matching`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L94-L99): item 2.
- [`Network.cap_glue_connected`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/Gluing.lean#L167-L176): item 3.
