# Cycle and path forms of a leafless bicyclic graph

Suppose $G=(V,E)$ is a finite connected simple graph, $|E|=|V|+1$, and no vertex has degree one. The entire graph, including every edge and vertex, has one of these forms:

- Two vertex-disjoint cycles and a path of positive length between them. Only the two ends of the path lie on the cycles, one on each.
- Two cycles meeting in just one vertex.
- Three distinct paths between the same two distinct vertices, pairwise disjoint except for their ends. All three lengths are positive and at most one is one. Equivalently, this is the union of two cycles whose intersection as subgraphs is a path of positive length.

Paths have no repeated vertices and length counts edges. Cycles are taken as subgraphs, with length at least three and no vertex repeated except at closure.

## Depends on

- [Finite simple graph](../../../../../GraphTheory/planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Degree of a vertex](../../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md)
- [Internally disjoint walks](../../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/internally-disjoint.md)

## Proof depends on

- [Branch degrees in a leafless bicyclic graph](branch-degrees-in-a-leafless-bicyclic-graph.md)
- [Decomposition into maximal bare paths](decomposition-into-maximal-bare-paths.md)
- [A connected graph admits a spanning tree](../../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-is-tree-le.md)
- [Unique paths in a tree](../../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-unique-path.md)
- [Connected graph with $|V| - 1$ edges is acyclic, and conversely](../../../../../GraphTheory/planar-graphs-and-minors/euler-s-formula-and-cycle-rank/connected-card-edges-eq-iff-is-acyclic.md)

## Sources

- Xiaoling Sun, Yubin Gao and Jianwei Du, [*On symmetric division deg index of unicyclic graphs and bicyclic graphs with given matching number*](https://www.aimspress.com/aimspress-data/math/2021/8/PDF/math-06-08-523.pdf#page=2), *AIMS Mathematics* **6** (2021), no. 8, §1, p. 9021, Figure 1 and the paragraphs around it, for the two kinds of base, the possible path lengths and the description by attaching trees.
- Radoslav Fulek and János Pach, [*A computational approach to Conway’s thrackle conjecture*](https://users.renyi.hu/~pach/publications/thrackleLNCS0080910.pdf), authors’ copy dated August 2010, §1, p. 2, Figure 2 (including the shared-path description), and §2, p. 5, paragraph before Figure 4 (leafless case in the thrackle reduction).
- Oscar Levin, [*Discrete Mathematics: An Open Introduction*](https://discrete.openmathbooks.org/dmoi3/sec_trees.html), third edition, 12 August 2025, §4.2, Propositions 4.2.1, 4.2.3 and 4.2.4 and the discussion of spanning trees, for tree paths, leaves and edge counts.
- Radoslav Fulek, [*Intersection Patterns of Edges in Topological Graphs*](https://doi.org/10.5075/epfl-thesis-5334), EPFL thesis 5334 (2012), §3, p. 12, Figure 2 and the three dumbbell types; §3.1, pp. 15–16, application to a minimal counterexample (not read; unverified).
