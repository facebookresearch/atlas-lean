# Check one path proposed by quantified gate addresses

At every level take two $B$-bit names and a decoder into gate identifiers. For a disjunction
follow the first proposed wire, rejecting a nonedge. For a conjunction follow the second wire,
accepting a nonedge. A reached literal fixes the verdict immediately. Count at most one type
and one wire lookup per level, and reserve one final test at the depth boundary.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The reverse path-checking program and its lookup convention are defined here.
