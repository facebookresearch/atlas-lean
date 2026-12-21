# Implicit row-major adjacency query

Given a local machine, an input, a work budget and an address $j$, return the bit in row
$\lfloor j/V\rfloor$ and column $j\bmod V$, or no bit past the $V^2$-bit matrix. Decode the
two vertex numbers and compare the destination with each possible local successor of the source.
Accepting configurations link to the extra sink. The matrix itself is never constructed.

## Sources

- Arora–Barak, 8 January 2007 joint web draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The row here is the source and the column the successor, implementing the directed path from the initial configuration to acceptance.
