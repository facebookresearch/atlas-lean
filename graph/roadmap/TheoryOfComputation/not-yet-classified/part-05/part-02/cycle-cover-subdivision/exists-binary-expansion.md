# Removing any number of parallel unit arcs without changing the permanent

For a finite zero-one adjacency matrix $A$, adding $k$ to its $u, v$ entry has the same permanent
as a zero-one matrix on exactly $|V|+k$ vertices. The proof uses one looped subdivision per
additional arc, including when $u=v$ or when $A$ already contains the arc. At $k=0$ the original
matrix suffices.

## Sources

- Arora and Barak, 8 January 2007 draft, proof of Theorem 9.8, p. 178, <https://theory.cs.princeton.edu/complexity/book.pdf>. This is the source's replacement of a nonnegative edge multiplicity by nonparallel unit arcs, with the number of vertices made explicit.
