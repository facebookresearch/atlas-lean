# A surviving directed path

For an adjacency table on vertices $V$, a set $S$ of surviving vertices and endpoints $a,b$,
both endpoints must belong to $S$ and a directed walk from $a$ to $b$ must stay in $S$.
The graph need not be symmetric. A surviving vertex reaches itself using no edges.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. The example introduces fair node failures. Here the surviving subgraph is induced by the retained vertex mask, and both endpoints must be retained.
