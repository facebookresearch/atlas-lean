# Counting the two kinds of edge removals

Let $G$ be a finite undirected graph, loops and parallel edges allowed, with a crossing-free drawing in $\mathbb{R}^2$ as in [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md). Let $G$ be connected with $v\ge 1$ vertices, $e$ edges and $f$ faces. Delete the edges one at a time in any order, each with its arc. Every deletion is of one of two kinds: the edge borders two different faces of the current drawing (kind 1), or it has the same face on both sides (kind 2). Exactly $f-1$ of the $e$ deletions are of kind 1 and exactly $v-1$ are of kind 2, so

$$
e=(f-1)+(v-1).
$$

## Depends on

- [Crossing-free drawings of finite multigraphs in the plane](topological-drawings-of-plane-multigraphs.md)

## Proof depends on

- [Deleting an edge that borders two different faces merges them](deleting-an-edge-between-two-faces-merges-them.md)
- [Deleting an edge with the same face on both sides adds a component](deleting-an-edge-with-the-same-face-on-both-sides-splits-a-component.md)
- [A drawing without edges has one face](a-drawing-without-edges-has-one-face.md)

## Sources

- S. Felsner, [*Geometric Graphs and Arrangements*](https://page.math.tu-berlin.de/~felsner/Buch/gga-book.pdf), Vieweg, 2004 (author's copy dated 16 December 2003), §1.3, p. 4, end of the edge-removal proof of Theorem 1.3. The source reads: "In the original graph we have one component and $f$ faces. The final graph consisting of isolated vertices has $v$ components and one face. Therefore, the number of edge removals of type (1) and (2) was $f-1$ and $v-1$ respectively. The total number of edge removals was $e$, hence, $e=(f-1)+(v-1)$."
