# Capping a three-edge cut preserves the hypotheses of the matching theorem

Let $N$ be a simple [oriented finite network](oriented-finite-network.md) with vertex set $V$ and edge set $E$, such that $\Gamma(N)$ is 3-regular and $N$ is [three-edge-connected](three-edge-connected-network.md). Let $B\subseteq V$ be such that for every edge $e$ exactly one of $\mathrm{tail}\,e$ and $\mathrm{head}\,e$ lies in $B$; the **black end** of an edge is its tail if the tail lies in $B$ and its head otherwise. Let $A\subseteq V$ satisfy $|\partial A|=3$, $|A|\ge2$ and $|V\setminus A|\ge2$, and let $N_A$ be the [cap](cap-of-a-network.md) of $N$ at $A$. Let $B_A$ be the set of vertices of $N_A$ consisting of $B\cap A$, together with the new vertex $*$ when no edge of $\partial A$ has its black end in $A$. Then:

1. $N_A$ is simple and $\Gamma(N_A)$ is 3-regular;
2. $N_A$ is three-edge-connected;
3. for every edge $e$ of $N_A$, exactly one of $\mathrm{tail}\,e$ and $\mathrm{head}\,e$ lies in $B_A$;
4. if $D$ is an [exact dual](exact-dual-of-a-network.md) of $N$, then there are a finite set $L$ and a network on $L$ with edge set the region edges of $A$ that is an exact dual of $N_A$;
5. $N_A$ has fewer vertices than $N$.

## Depends on

- [Oriented finite network](oriented-finite-network.md)
- [Cuts and three-edge-connected networks](three-edge-connected-network.md)
- [Exact dual of a network](exact-dual-of-a-network.md)
- [Cap of a network at a vertex set](cap-of-a-network.md)

## Sources

- [`Network.cap_simple`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L352-L354) and [`Network.cap_cubic`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L360-L362): item 1.
- [`Network.cap_threeConnected`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L230-L231): item 2.
- [`Network.blackEndpoint`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/StateDisk.lean#L212-L213), [`Network.blackCut`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/StateDisk.lean#L235-L236), [`Network.capBlack`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L377-L379) and [`Network.cap_coloring`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L381-L384): item 3. The auxiliary [`threeCut_black_card`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/ThreeCuts.lean#L367-L370) shows that a three-edge cut has either none or all three black ends in $A$.
- [`Network.cap_duality`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CappedDuality.lean#L148-L150): item 4.
- [`Network.cap_card_lt`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Hamiltonian/CappedDuality.lean#L162): item 5, as $|A|+1<|V|$ when $|V\setminus A|\ge2$.
