# Right neighborhood of a left set in a labeled bipartite graph

There are $N$ vertices on each side and $D$ labels at each left vertex. The table $G$ sends
each left vertex and label to one right endpoint. Its neighborhood on a left set $S$ consists
of all endpoints obtained from $S$ and all labels; repeated endpoints count only once.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1, Definition 4.3 and Theorem 4.4, p. 82: Bip(N,D) numbers D neighbors per left vertex, chosen with replacement. Here the endpoint table keeps repeated labels while its set-valued neighborhood counts each reached vertex only once.
