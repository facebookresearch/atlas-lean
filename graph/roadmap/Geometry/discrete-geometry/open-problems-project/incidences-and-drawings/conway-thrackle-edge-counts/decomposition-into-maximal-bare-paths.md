# Decomposition into maximal bare paths

Let $G$ be a finite connected simple graph of minimum degree at least two containing at least two distinct cycle subgraphs. Its maximal bare paths, including returning cycles, partition the edges of $G$. Each vertex of degree two is internal to exactly one piece, and different pieces can meet only at branch vertices.

At a branch vertex $v$, the total number of ends of the pieces there is $\deg_G(v)$, counting a return twice. A single edge between branch vertices counts as a piece with no internal vertices.

## Depends on

- [Maximal bare paths and returning cycles](maximal-bare-paths-and-returning-cycles.md)
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md)
- [Degree of a vertex](../../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)

## Proof depends on

- [Edges of a cycle](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/edges.md)
- [An edge leaves every nonempty proper vertex set of a preconnected graph](../../../../../GraphTheory/paths-cycles-connectivity/reachability-and-connectedness/exists-adj-of-mem-of-not-mem.md): applied to the vertex set of a cycle whose vertices all have degree two in $G$.

## Sources

- Michael Missethan, [*Global and local properties of random planar graphs*](https://repository.tugraz.at/publications/marc21/4rqnq-y1205/files/75136.pdf?preview=0#page=47), doctoral thesis, Graz University of Technology, February 2022, §1.4.1, pp. 15–16, Figure 1.6 and §2.2.3, p. 35, for the core decomposition and its inverse by subdivision. Here the graph is its own core.
