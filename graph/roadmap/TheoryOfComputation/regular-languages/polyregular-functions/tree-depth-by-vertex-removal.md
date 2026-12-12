# Tree-depth bound by vertex removal

Bojańczyk and Klin bound the tree-depth of a graph by removing one vertex and bounding the tree-depth of each remaining connected component.

Graphs are undirected and without parallel edges, viewed as structures whose universe is the set of vertices, with one binary relation for the edges. For integers $k \ge 1$, the graphs of *tree-depth at most $k$* are defined by induction on $k$. A graph has tree-depth at most $1$ (the source says tree-depth $k = 1$) if it has no edges. For $k > 1$, a graph has tree-depth at most $k$ if it has a vertex $v$ such that, after removing $v$, every connected component of the remaining graph has tree-depth at most $k - 1$. The vertex $v$ is chosen once for the whole graph, even when the graph is disconnected.

This is the source's definition, and on disconnected graphs it differs from the usual tree-depth. In the usual notion, the tree-depth of a disconnected graph is the maximum of the tree-depths of its connected components, and a vertex is removed only from a connected graph, so each component loses a vertex of its own; here one vertex is removed from the whole graph. So two disjoint edges have tree-depth at most $3$ but not at most $2$ here, while their usual tree-depth is $2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 7, first paragraph (graphs as structures) and Definition 7.1 (tree-depth).
- J. Nešetřil and P. Ossona de Mendez, "On low tree-depth decompositions", *Graphs and Combinatorics* 31(6), 2015, 1941–1963, [doi:10.1007/s00373-015-1569-7](https://doi.org/10.1007/s00373-015-1569-7); read in the authors' version [arXiv:1412.1581v1](https://arxiv.org/abs/1412.1581v1), whose numbering is cited here: Section 1, Definition 1 and the sentence after it (the tree-depth of a disconnected graph is the maximum over its connected components), and characterization TD4 (the recursive definition, removing a vertex only from a connected graph).
