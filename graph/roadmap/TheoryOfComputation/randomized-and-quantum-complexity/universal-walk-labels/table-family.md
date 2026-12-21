# Universal traversal for every eligible table on the same vertex and label sets

Let $N$ be the vertex count and $D>0$ the label count. Consider any finite family of neighbor
tables on these sets. For each table, start and target, assume at most half the $D^t$
length-$t$ blocks miss the target. Put $k=(ND+2)\lceil\log_2 N\rceil+1$. Some common word
of length $kt$ visits every vertex from every start in all the tables. Polynomial traversal
length follows if the supplied single-pair hitting horizon is polynomial.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.2, Example 3.8, p. 54; gives polynomial length for connected regular undirected multigraphs. Here a half-miss bound at t and a count of all tables give length t((ND+2)⌈log₂N⌉+1).
