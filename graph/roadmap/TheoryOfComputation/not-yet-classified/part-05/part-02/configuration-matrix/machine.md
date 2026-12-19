# Binary nondeterministic transition directory

The $q$ control labels include the initial label and a designated subset of accepting labels.
On a nonaccepting label, an input bit or endmarker, a scanned work bit and a branch bit, return
no instruction or a new label, a write bit, and moves for both heads. No move means stay, false
moves left and true moves right. Accepting labels halt without reading another branch bit.

## Sources

- Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft, §4.4, proof of Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source represents the machine configuration graph by an implicit adjacency matrix. The local binary nondeterministic transition convention is defined here.
