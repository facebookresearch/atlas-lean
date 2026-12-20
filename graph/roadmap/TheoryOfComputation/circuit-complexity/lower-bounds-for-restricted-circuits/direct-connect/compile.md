# Local type and edge lookup for a quantified row predicate

Given a polarity list and a matrix predicate $R$ on input words and witness rows, a prefix gate
checks only whether one row extends its prefix. Full prefixes are or-gates pointing to the
minterms whose candidate inputs make $R$ true for those rows. Each minterm is an and-gate of
signed literals, not an input-dependent constant in the directory. A connection query uses at
most one matrix call and otherwise compares fields or at most $d$ rows of width $w$.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The padded type and edge directory for the supplied matrix is defined here; its lookup cost is not bounded merely by giving the matrix predicate.
