# Upper bound for the first Betti number of a flag complex on a fixed number of vertices

For every finite simple graph on $n\ge1$ vertices, the first rational Betti number of its
clique complex is at most $\lfloor n/2\rfloor\lceil n/2\rceil-(n-1)$. The graph need not be
connected or triangle-free.

Related work: J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
Entropy 24 (2022), 896, Proposition 3, p. 9. DOI 10.3390/e24070896.

## Sources

- Derived here from Mantel’s bound on each component, using Mathlib’s `SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.turanNumber_two`, and from the cycle-rank formula after deleting edges indexed by independent triangle-boundary rows.
