# Source and target identifiers of the implicit graph

For a machine, input length and budget, the source encodes its initial label, heads at zero and
blank work tape. The distinct target is the extra sink, even if the machine accepts immediately.
These identifiers require no knowledge of whether any computation accepts.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source represents the machine configuration graph by an implicit adjacency matrix. The source vertex and separate accepting sink in this layout are defined here.
