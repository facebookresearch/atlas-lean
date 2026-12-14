# Yao–Yao spanners with a multiple of six cones

For every integer $m\ge 6$ and every finite set $P$ of distinct planar points, the undirected graph $YY_{6m}(P)$ is a geometric $11.67$-spanner with Euclidean edge lengths under the following convention. All sites use the same angular grid beginning at the positive horizontal ray. A sector includes its first boundary ray in counterclockwise order and excludes its last. The outgoing Yao choice and the incoming pruning choice use Euclidean distance, taking one minimum when there is a tie.

The subscript is the total number $6m$ of cones; the bound applies starting with $36$ cones, not with $6$. It bounds the length of a shortest path, not the number of hops or the degree.

The proof uses the stretch bound $2$ for the six-cone Theta graph with ties broken, which Bauer and Damian quote without the non-degeneracy hypothesis that Bonichon et al. need (see the status on the [short paths for six-cone Theta edges](../six-cone-theta-edge-replacement-proof/short-yao-yao-paths-for-six-cone-theta-edges.md)). The related bound for non-degenerate point sets, with closed cones and every closest arc, is on the page [The six-cone Theta graph with every closest arc is a 2-spanner for non-degenerate point sets](../six-cone-theta-stretch-factor.md); it is not the bound used here, because the graph there has ties broken and half-open cones, and a path in the every-closest-arc graph with closed cones need not lie in it.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using the common half-open sector grid.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md), with Euclidean edge lengths.

## Proof depends on

- The stretch bound $2$ for the six-cone Theta graph with ties broken, for every finite point set, which Bauer and Damian quote from Bonichon et al. as their Theorem 1.
- [Short Yao–Yao paths for six-cone Theta edges](../six-cone-theta-edge-replacement-proof/short-yao-yao-paths-for-six-cone-theta-edges.md), with length at most $5.832$ times the length of the edge replaced.

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196; [author version](https://arxiv.org/abs/1206.3628v1), §1.1 (sector convention), Theorem 1 and §3, Theorems 7–8.
- N. Bonichon, C. Gavoille, N. Hanusse, and D. Ilcinkas, [*Connections between Theta-Graphs, Delaunay Triangulations, and Orthogonal Surfaces*](https://doi.org/10.1007/978-3-642-16926-7_25), WG 2010, pp. 266–278, for the six-cone Theta stretch result used by Bauer and Damian.
