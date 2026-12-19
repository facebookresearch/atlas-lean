# Counting successful survival masks by including or skipping vertices

Given a directed Boolean adjacency table, endpoints $a,b$, and an enumeration of vertices,
count the branches on which both endpoints survive and a surviving path connects them. An
included vertex supplies shortcuts for subsequent vertices; a skipped vertex supplies none.
A list containing each vertex once represents independent fair keep/fail decisions.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source identifies the favorable subgraph count. The executable shortcut recursion, which does not count paths, is given here.
