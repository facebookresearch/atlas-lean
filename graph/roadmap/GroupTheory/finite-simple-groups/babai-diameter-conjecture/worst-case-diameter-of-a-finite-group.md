# Worst-case Cayley diameter of a finite group

The *worst-case diameter* $\mathrm{diam}(G)$ of a finite group $G$ is defined as the maximum diameter of the undirected Cayley graph $\mathrm{Cay}(G, S)$ over all symmetric identity-free generating subsets $S \subseteq G \setminus \{1\}$.

Let $G$ be a finite group. For any symmetric generating set $S \subseteq G \setminus \{1\}$ ($S = S^{-1}$, $\langle S \rangle = G$), let $\mathrm{diam}(\mathrm{Cay}(G, S))$ denote the diameter of the undirected simple Cayley graph $\mathrm{Cay}(G, S)$, i.e., the least integer $\ell \ge 0$ such that every $g \in G$ is a product of at most $\ell$ elements of $S$. The *worst-case diameter* (or simply *diameter*) of $G$ is defined by

$$\mathrm{diam}(G) := \max_{\substack{S \subseteq G \setminus \{1\} \\ S = S^{-1},\ \langle S \rangle = G}} \mathrm{diam}\bigl(\mathrm{Cay}(G, S)\bigr),$$

with $\mathrm{diam}(G) = 0$ when $|G| = 1$. Since $G$ is finite, the collection of generating subsets is finite and nonempty (containing $G \setminus \{1\}$), so the maximum is well-defined and finite.

## Depends on

- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Word distance of a finite subset of a group](../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)

## Proof depends on

None.

## Sources

- L. Babai and Á. Seress, *On the diameter of permutation groups*, European J. Combin. 13(4) (1992), 231–243, Section 1, [DOI: 10.1016/s0195-6698(05)80029-0](https://doi.org/10.1016/s0195-6698(05)80029-0).
- H. A. Helfgott and Á. Seress, *On the diameter of permutation groups*, Ann. of Math. 179(2) (2014), 611–658, Section 1.1, [DOI: 10.4007/annals.2014.179.2.4](https://doi.org/10.4007/annals.2014.179.2.4).
