# Spanning trees containing an edge and spanning trees of the contraction

Let $G$ be a finite connected network in the sense of [Contracted network along an edge set](contracted-network.md), so that loops and parallel edges are allowed, and let $e$ be an edge of $G$ that is not a loop. Spanning trees are sets of edges, as on [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md); in particular no spanning tree contains a loop. The edges of the contracted network $G/e$ are the edges of $G$, and $e$ is a loop of $G/e$. Then

$$
t\longmapsto t\setminus\{e\}
$$

is a bijection from the set of spanning trees of $G$ that contain $e$ onto the set of spanning trees of $G/e$, with inverse $s\mapsto s\cup\{e\}$. If $G$ has exactly two vertices, then $G/e$ has one vertex, and the tree $\{e\}$ corresponds to the empty spanning tree of $G/e$. Deleting the loop $e$ from $G/e$, as some authors do when contracting, changes no spanning tree of $G/e$.

## Depends on

- [Contracted network along an edge set](contracted-network.md)
- [Weighted spanning-tree law on a finite network](weighted-spanning-tree-law.md)

## Proof depends on

None.

## Sources

- R. Lyons and Y. Peres, [*Probability on Trees and Networks*](https://rdlyons.pages.iu.edu/prbtree/book_corr.pdf), Cambridge University Press, 2016, corrected online version of 8 November 2020, Comments on Exercises, comment on Exercise 4.30, p. 608, for the one-to-one correspondence, preserving the product of conductances, between the spanning trees of a finite network with an added edge $e$ joining distinct vertices $a$ and $z$ that contain $e$ and the spanning trees of the network with $a$ and $z$ identified; §4.2, p. 106, for contraction of an edge of a finite network producing a multigraph whose other edges are identified with those of $G$. Keeping $e$ as a loop of $G/e$, and the two-vertex case, are derived here.
- G. Grimmett, *Probability on Graphs: Random Processes on Graphs and Lattices*, 2nd edition, Cambridge University Press, 2018, §2.1, proof of Theorem 2.1, p. 22, for the one-to-one correspondence by contraction between the spanning trees containing a given edge and the spanning trees of the contracted graph, for graphs without loops or parallel edges (§1.1, p. 1); author's copy dated January 2018: <https://www.statslab.cam.ac.uk/~grg1000/books/pgs2e-draft.pdf>.
