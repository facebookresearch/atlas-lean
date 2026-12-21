# EFX allocations exist for graphical valuations

A graphical instance is given by a graph $G = (N, E)$ without parallel edges whose vertices are the agents and whose edges are the goods. Each agent $i$ has a monotone valuation $v_i : 2^E \to \mathbb{R}_{\ge 0}$, and every edge not incident to $i$ is irrelevant to $i$: $v_i(S \cup \{e\}) = v_i(S)$ for all $S \subseteq E$ and every edge $e \not\ni i$. For every graphical instance a complete EFX allocation exists and can be computed in polynomial time. In contrast, an EFX orientation (a complete EFX allocation in which every edge is given to one of its endpoints) need not exist.

## Depends on

- [Partial EFX allocation with an unallocated pool](partial-efx-allocation-with-pool.md)
- [Completeness of an allocation](is-complete.md)
- [Envy-freeness up to any good](../../../cooperative-games/fair-division-of-indivisible-goods/fair-division-of-indivisible-goods-ef1-via-envy/is-efx.md)

## Sources

- G. Christodoulou, A. Fiat, E. Koutsoupias, A. Sgouritsa, "Fair allocation in graphs", EC 2023.
- G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, [*EFX Allocations on Graphs*](https://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/fair-allocations-on-graphs.pdf), authors' version of 15 March 2025, §2 (p. 3) and §4, Theorem 3 (p. 6).
