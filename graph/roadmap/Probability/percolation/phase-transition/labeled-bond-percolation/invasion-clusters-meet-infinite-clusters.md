# Invasion clusters meet infinite clusters

Let $G$ be an infinite connected simple graph of bounded degree, regarded as a [labelled bond graph](labelled-independent-bond-law.md) with one label for each edge. In the common-label coupling every edge $e$ carries an independent uniform random variable $U_e$ on $[0,1]$. For $p \in [0,1]$, a *$p$-cluster* is a connected component of the graph with all vertices of $G$ and the edges $e$ with $U_e \le p$. Let $p^* \in [0,1)$ be a level at which $G$ [exhibits uniform percolation](uniform-percolation-at-a-level.md). Then, on a single event of probability one, for every $p \in (p^*, 1]$ and every vertex $x$ the [invasion cluster](invasion-cluster-of-a-vertex.md) of $x$ contains an edge of some infinite $p$-cluster.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Uniform labels for all bonds](independent-bond-percolation-with-edge-labels/uniform-label-law.md)
- [Retained labels](independent-bond-percolation-with-edge-labels/retained-labels.md)
- [Set of infinite clusters](independent-bond-percolation-with-edge-labels/infinite-clusters.md)
- [Uniform percolation at a level](uniform-percolation-at-a-level.md)
- [Invasion cluster of a vertex](invasion-cluster-of-a-vertex.md)

## Proof depends on

- [Invasion clusters contain balls of every radius](invasion-clusters-contain-large-balls.md)

## Sources

- O. Häggström, Y. Peres and R. H. Schonmann, Percolation on transitive graphs as a coalescent process: relentless merging followed by simultaneous uniqueness, in *Perplexing Problems in Probability* (Festschrift for H. Kesten), Progr. Probab. 44, Birkhäuser (1999), 69–90; read in the authors' manuscript of 8 July 1999, <https://www.math.ucla.edu/~rhs/papers/hps.pdf>, Proposition 3.1, p. 10, with its proof on pp. 12–14.
