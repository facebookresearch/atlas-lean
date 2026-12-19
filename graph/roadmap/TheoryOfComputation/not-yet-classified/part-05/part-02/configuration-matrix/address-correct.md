# Serial decoding agrees with row-major access and bounds every address prefix

For each address word the serial reader returns the bit indexed by its unsigned value, with
no bit beyond the matrix. For every prefix and next digit the unreduced shift-and-add value
is at most $2V^2+1$. Thus even arbitrarily padded or overflowing queries need no growing
work register. The mixed-radix vertex decoding then uses divisions on the bounded index.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source represents the machine configuration graph by an implicit adjacency matrix. The serial prefix bound and the saturated address decoder are proved correct here.
