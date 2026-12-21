# Quotient projection bounds Schreier graph diameter by Cayley graph diameter

For any finite group $G$, subgroup $H \le G$, and symmetric identity-free generating set $S$ of $G$, the coset projection $g \mapsto Hg$ is a surjective $1$-Lipschitz graph map from $\mathrm{Cay}(G, S)$ onto $\mathrm{Sch}(G, H, S)$, yielding $\mathrm{diam}(\mathrm{Sch}(G, H, S)) \le \mathrm{diam}(\mathrm{Cay}(G, S))$.

Let $G$ be a finite group, let $H \le G$ be a subgroup, and let $S \subseteq G \setminus \{1\}$ be a symmetric generating set of $G$. Define the coset projection $\pi : G \to H \backslash G$ by $\pi(g) = Hg$.

Then $\pi$ maps every edge $\{g, gs\}$ of $\mathrm{Cay}(G, S)$ to an edge (possibly a loop) between $Hg$ and $Hgs$ in $\mathrm{Sch}(G, H, S)$, and $\pi$ is surjective. Consequently, $\mathrm{Sch}(G, H, S)$ is connected, shortest-path distances obey

$$d_{\mathrm{Sch}(G, H, S)}(Hg_1, Hg_2) \le d_{\mathrm{Cay}(G, S)}(g_1, g_2) \qquad (g_1, g_2 \in G),$$

and the diameters satisfy

$$\mathrm{diam}(\mathrm{Sch}(G, H, S)) \le \mathrm{diam}(\mathrm{Cay}(G, S)).$$

## Depends on

- [Undirected Schreier coset multigraph of a finite group](schreier-coset-graph.md)
- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Diameter and uniform eccentricity of a finite Cayley graph](cayley-graph-distance-and-word-length.md)

## Proof depends on

- [Undirected Schreier coset multigraph of a finite group](schreier-coset-graph.md)
- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Diameter and uniform eccentricity of a finite Cayley graph](cayley-graph-distance-and-word-length.md)
- [Connected components and connectedness criterion for finite Cayley graphs](cayley-graph-connectedness-criterion.md)

## Sources

- L. Babai and Á. Seress, *On the diameter of permutation groups*, European J. Combin. 13(4) (1992), 231–243, Section 2, [DOI: 10.1016/s0195-6698(05)80029-0](https://doi.org/10.1016/s0195-6698(05)80029-0).
- S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bull. Amer. Math. Soc. 43(4) (2006), 439–561, Section 11.1, [DOI: 10.1090/s0273-0979-06-01126-8](https://doi.org/10.1090/s0273-0979-06-01126-8).
