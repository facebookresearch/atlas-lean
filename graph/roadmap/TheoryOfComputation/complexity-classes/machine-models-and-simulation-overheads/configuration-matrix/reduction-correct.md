# Bounded machine acceptance equals reachability in the implicit matrix

For a binary nondeterministic machine on an $n$-bit input, acceptance without leaving $w+1$
work cells is equivalent to a finite directed path from the encoded blank starting state to
the final sink. Edges in the path are precisely the true bits of the row-major query procedure.
This holds for arbitrary branch lengths, including cycles, rejection, and immediate acceptance.

## Sources

- Arora–Barak, 8 January 2007 joint web draft, §4.4, Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the configuration-graph map for the stated local model, not the full class-completeness theorem for a list-encoded graph.
