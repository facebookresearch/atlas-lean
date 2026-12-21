# Nearest opposite values below and above the current weight determine block sensitivity

A symmetric Boolean function is supplied by its values on Hamming weights. Divide
the number of ones by the downward gap and the number of zeros by the upward gap,
rounding both down. Their sum is the maximum size of a pairwise disjoint family of
sensitive blocks, and an actual family attains it. A missing direction uses a gap
one larger than the available population, so contributes zero.

## Sources

- S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 draft, §11.4, Definition 11.19, block sensitivity, p. 217, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines block sensitivity. The exact layer formula is local. Proved here.
