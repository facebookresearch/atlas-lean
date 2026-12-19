# Error probability of the matching lattice on random two-colouring graphs

Let $m \ge 1$, $r \ge 2$ and $s \ge 1$, and let $\mathfrak M_m$ be the [matching lattice](perfect-matching-function-and-the-matching-lattice.md) with these parameters. For any $\mathcal M_1, \mathcal M_2 \in \mathfrak M_m$, the [error family](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md) $\delta_-(\mathcal M_1, \mathcal M_2)$ satisfies

$$\Pr[\mathrm{E}_- \in \delta_-(\mathcal M_1, \mathcal M_2)] \le (1 - 2^{-s})^{\sqrt r / s} \cdot m^{2s},$$

for the random two-colouring graph $\mathrm{E}_-$.

## Depends on

- [Legitimate lattices and the distance of a monotone function](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md)
- [The perfect matching function, the matching lattice and the random test graphs](perfect-matching-function-and-the-matching-lattice.md)

## Proof depends on

- [Edges of a forest fall into the two-colouring graph independently](edges-of-a-forest-fall-into-the-two-coloring-graph-independently.md)
- [Disjoint small matchings contain a large subfamily whose union is a forest](disjoint-matchings-contain-a-large-forest-subfamily.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.11.2, Lemma 9.37 and its proof, pp. 279–280, with the count that at most $m^{2s}$ sets are added in forming the closure $(\mathcal A_1 \cup \mathcal A_2)^\star$, and the inequality (9.8): $\Pr[\mathrm{E}_- \in \ulcorner E_0 \urcorner \setminus \ulcorner \mathcal A \urcorner] \le (1 - 2^{-s})^{\sqrt r / s}$ for $\mathcal A \subseteq \mathrm{Per}_s$ and $\mathcal A \vdash E_0$.
