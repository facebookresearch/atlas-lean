# Gallai-Edmonds Structure and Blossoms

- [Approximate maximum weight matchings in general graphs](approximate-maximum-weight-matching.md)
- [Hopcroft–Karp phase bound in finite general graphs](phase-bound-shortest-augmenting-paths.md)
- [Alternating forests, flowers and blossoms of a matching](alternating-forests-and-blossoms.md)
- [Factor-critical graphs and near-perfect matchings](factor-critical-graphs.md)
- [Every vertex set bounds the matching number through its odd components](odd-components-bound-matching-number.md)
- [Edmonds' blossom shrinking lemma](edmonds-blossom-shrinking-lemma.md)
- [Even and odd levels, tenacity and bridges for minimum-length alternating paths](levels-tenacity-and-bridges.md)
- [The Gallai-Edmonds partition D(G), A(G), C(G)](gallai-edmonds-partition.md)
- [Tutte-Berge min-max formula for the maximum matching size](tutte-berge-min-max-formula.md)
- [Micali-Vazirani maximum matching in O(m sqrt n) time with Vazirani's correctness proof](micali-vazirani-matching-algorithm.md)
- [Gallai's lemma: connected graphs without essential vertices are factor-critical](gallai-lemma-factor-critical.md)
- [Tutte's perfect matching criterion via odd components of vertex deletions](tutte-perfect-matching-criterion.md)
- [Gallai-Edmonds structure theorem for maximum matchings](gallai-edmonds-structure-theorem.md)
- [Correctness and running time of Edmonds' cardinality blossom algorithm](edmonds-cardinality-blossom-algorithm.md)
- [Duan-Pettie linear-time approximation for maximum weight matching in general graphs](duan-pettie-linear-time-approximation.md)
- [Matching Weight](matching-weight.md)
- [Is Approximate Maximum Weight Matching](is-approximate-maximum-weight-matching.md)
- [Is Approximate Maximum Matching](is-approximate-maximum-matching.md)
- [Bounded integer weights and exactness of sufficiently accurate approximations](integer-weight-approximation-is-optimal.md)
- [Is Shortest Augmenting Walk](is-shortest-augmenting-walk.md)
- [Is Shortest Augmenting Phase](is-shortest-augmenting-phase.md)

## Odd components and Tutte deficiency

For a finite simple graph $G = (V, E)$, write $\nu(G)$ for its
[matching number](../endpoint-deletion-in-matchings/matching-num.md) and $o(G)$ for the
number of connected components with an odd number of vertices. A matching
[misses a vertex](../alternating-path-levels/is-free-alternating-path.md) if none of its edges contains that vertex.

- [Vertex-set deficiency](vertex-set-deficiency.md): $\operatorname{def}_G(X) = o(G - X) - |X|$ for $X \subseteq V$.
- [Tutte deficiency](tutte-deficiency.md): the maximum $\operatorname{def}(G)$ of these values over all vertex sets.
- [Tutte deficiency properties](tutte-deficiency-properties.md): $\operatorname{def}(G) \ge o(G) \ge 0$ and $\operatorname{def}_G(X) \equiv |V| \pmod 2$ for every $X \subseteq V$.

## Sources

- W. T. Tutte, "The factorization of linear graphs", Journal of the London Mathematical Society 22 (1947).
- C. Berge, "Sur le couplage maximum d'un graphe", Comptes Rendus de l'Academie des Sciences Paris 247 (1958).
- L. Lovasz, M. D. Plummer, "Matching Theory", Annals of Discrete Mathematics 29, North-Holland (1986).
