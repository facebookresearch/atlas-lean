# Stability of infinite clusters on quasi-transitive graphs

Let $G$ be an infinite, connected, locally finite, quasi-transitive simple graph, regarded as a [labelled bond graph](labelled-independent-bond-law.md) with one label for each edge, and let $p_c$ be its critical parameter. In the common-label coupling every edge $e$ carries an independent uniform random variable $U_e$ on $[0,1]$. For $p \in [0,1]$, a *$p$-cluster* is a connected component of the graph with all vertices of $G$ and the edges $e$ with $U_e \le p$. Then, on a single event of probability one, for all $p_1 < p_2$ in $(p_c, 1]$ every infinite $p_2$-cluster contains an infinite $p_1$-cluster.

The almost sure event does not depend on $p_1$ and $p_2$. If $p_c = 1$, the statement is empty.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Uniform labels for all bonds](independent-bond-percolation-with-edge-labels/uniform-label-law.md)
- [Retained labels](independent-bond-percolation-with-edge-labels/retained-labels.md)
- [Set of infinite clusters](independent-bond-percolation-with-edge-labels/infinite-clusters.md)
- [Locally finite](independent-bond-percolation-with-edge-labels/locally-finite.md)
- [Quasi-transitive](independent-bond-percolation-with-edge-labels/quasi-transitive.md)
- [Critical threshold](independent-bond-percolation-with-edge-labels/pc.md)

## Proof depends on

- [Stability of infinite clusters under uniform percolation](cluster-stability-under-uniform-percolation.md)
- [The number of infinite clusters on a quasi-transitive graph is 0, 1 or infinity](zero-one-infinity-law-for-infinite-clusters.md)

## Sources

- O. Häggström, Y. Peres and R. H. Schonmann, Percolation on transitive graphs as a coalescent process: relentless merging followed by simultaneous uniqueness, in *Perplexing Problems in Probability* (Festschrift for H. Kesten), Progr. Probab. 44, Birkhäuser (1999), 69–90; read in the authors' manuscript of 8 July 1999, <https://www.math.ucla.edu/~rhs/papers/hps.pdf>, Theorem 1.4, p. 5, proved from Theorem 2.3 on p. 9. The source credits R. H. Schonmann with the version in which $p_1$ and $p_2$ are fixed before the almost sure event.
