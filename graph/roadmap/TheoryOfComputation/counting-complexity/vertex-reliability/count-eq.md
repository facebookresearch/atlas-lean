# The enumeration counts masks with an actual surviving directed path

Given a finite directed graph, endpoints $a,b$, and a list enumerating the vertices exactly
once, the number returned by the shortcut recursion equals the number of vertex subsets on
which both endpoints survive and $a$ reaches $b$ in the induced graph. Multiple paths in one
mask do not give extra multiplicity; a repeated endpoint requires just one surviving vertex.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 9.1, p. 171, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source counts favorable subgraphs under fair failures. Here the count is indexed by surviving vertices, including isolated ones.
