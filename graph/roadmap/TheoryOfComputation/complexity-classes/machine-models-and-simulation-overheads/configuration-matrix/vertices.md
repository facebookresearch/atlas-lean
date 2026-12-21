# Vertex count of the configuration matrix

For $q$ labels, $n$ input bits and $w+1$ work bits, enumerate every control, head-position and
tape-content combination in mixed radix, then add one accepting sink. This counts unreachable
configurations as well; none must be found or removed before requesting an adjacency bit.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source represents the machine configuration graph by an implicit adjacency matrix. The mixed-radix vertex count for this particular bounded machine is proved by its construction here.
