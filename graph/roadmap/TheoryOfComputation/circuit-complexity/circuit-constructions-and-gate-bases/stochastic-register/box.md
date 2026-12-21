# Fair-coin circuit directory for local updates

An instruction has three register addresses and eight hardwired three-output mux trees. The
sampler in a row has a natural threshold at each internal node. Each level has its own bank
of $b$ fresh fair bits. A threshold
comparison uses one binary AND or OR for each bit of that bank; its leaf is a constant. A
three-bit address decoder selects the tree's output, which is latched at the listed addresses.
Untouched wires are shared rather than copied into gates.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses dyadic sampling in a local matrix column. The conditional mux-and-decoder circuit directory is defined here.
