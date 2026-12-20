# Diameter and uniform eccentricity of a finite Cayley graph

For a finite group $G$ with symmetric identity-free generating set $S$, every vertex of $\mathrm{Cay}(G, S)$ has the same eccentricity, and the graph diameter equals $\max_{x \in G} d_S(1, x) = \min\{m \in \mathbb{N} : \bigcup_{j=0}^{m} S^j = G\}$.

Let $G$ be a finite group and let $S \subseteq G \setminus \{1\}$ be a symmetric generating set ($S = S^{-1}$, $\langle S \rangle = G$), with word distance $d_S(g, h)$ on the connected Cayley graph $\mathrm{Cay}(G, S)$ and powers $S^0 = \{1\}$, $S^{m+1} = S^m S$.

Then the metric $d_S$ is left-$G$-invariant ($d_S(ag, ah) = d_S(g, h) = d_S(1, g^{-1} h)$ for all $a, g, h \in G$), every vertex $g \in G$ has the same eccentricity $\max_{h \in G} d_S(g, h) = \max_{x \in G} d_S(1, x)$, and the diameter of $\mathrm{Cay}(G, S)$ satisfies

$$\mathrm{diam}\bigl(\mathrm{Cay}(G, S)\bigr) = \max_{x \in G} d_S(1, x) = \min\Bigl\{m \in \mathbb{N} : \bigcup_{j=0}^{m} S^j = G\Bigr\}.$$

## Depends on

- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Word distance of a finite subset of a group](../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)

## Proof depends on

- [Regular Cayley graph](../../../Probability/random-walks/recurrence-and-walks-on-graphs-and-groups/return-probabilities-of-random-walks-on-cayley-g/regular-cayley-graph.md)
- [Word distance of a finite subset of a group](../../../Geometry/geometric-group-theory/actions-and-coarse-geometry/hilbert-space-compression/word-dist.md)
- [Finite Cayley graphs are vertex-transitive](cayley-graph-vertex-transitivity.md)
- [Connected components and connectedness criterion for finite Cayley graphs](cayley-graph-connectedness-criterion.md)

## Sources

- T. Tao, *Expansion in Finite Simple Groups of Lie Type*, Graduate Studies in Mathematics 164, American Mathematical Society (2015), Chapter 1, Section 1.1, [DOI: 10.1090/gsm/164](https://doi.org/10.1090/gsm/164).
- A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Birkhäuser (1994), Chapter 1, [DOI: 10.1007/978-3-0346-0332-4](https://doi.org/10.1007/978-3-0346-0332-4).
