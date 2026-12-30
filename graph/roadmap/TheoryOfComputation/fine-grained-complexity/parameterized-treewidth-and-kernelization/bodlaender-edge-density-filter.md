# Edge-density filter in Bodlaender's algorithm

In [Bodlaender's linear-time FPT algorithm for treewidth](bodlaender-linear-time-treewidth.md): *Edge-density filter*: check $|E| \le k n$ (any graph with $\operatorname{tw}(G) \le k$ is $k$-degenerate and has at most $k n$ edges).

## Depends on

- [An irreflexive symmetric relation](../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md): $G$ is a finite simple undirected graph on $n$ vertices.
- [Edges of a simple graph as a finite set](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/edge-finset.md): each unordered edge in $E$ counts once.
- [Tree-width at most $k$](../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md): the threshold $k$ is a natural number.
- [Degenerate graph](../../../GraphTheory/graph-coloring/part-01/degeneracy-and-greedy-coloring/is-degenerate.md)

## Proof depends on

- [A graph of tree-width at most $k$ is $k$-degenerate](../../../GraphTheory/graph-families-and-operations/logical-structure-of-graph-classes/flip-width-containments/tree-width-bounds-degeneracy.md)
- [Degenerate graphs have degeneracy orderings](../../../GraphTheory/graph-coloring/part-01/degeneracy-and-greedy-coloring/exists-degeneracy-ordering.md): at most $k$ later neighbors per vertex.
- [Counting through a map that is injective on a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card-le-card-of-inj-on.md): an edge is determined by its earlier endpoint and the position of the other endpoint among its later neighbors.
- [Counting a finite Cartesian product](../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md): $n$ choices of vertex and $k$ possible positions.
- [Twice the number of edges](../../../GraphTheory/graphs-subgraphs-homomorphisms/the-degree-sum-formula/twice-the-number-of-edges.md): the total length of the adjacency lists when each edge is listed at both ends.

## Expansion

- An exact statement here of Bodlaender's edge-density test, including its hypotheses, input representation and running time, after a first-hand check of the cited paper.

## Sources

- H. L. Bodlaender, "A linear-time algorithm for finding tree-decompositions of small treewidth", *SIAM Journal on Computing* 25(6):1305–1317, 1996, doi:10.1137/S0097539793251219 (not read; unverified).
