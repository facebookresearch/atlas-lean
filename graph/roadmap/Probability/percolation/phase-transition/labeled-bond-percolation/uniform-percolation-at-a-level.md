# Uniform percolation at a level

Let $G$ be an infinite connected simple graph with vertex set $V$, regarded as a [labelled bond graph](labelled-independent-bond-law.md) with one label for each edge, and let $p \in [0,1]$. For $x \in V$ and $R \in \mathbb{N}$, the ball $B(x, R)$ is the set of edges of $G$ both of whose endpoints are at graph distance at most $R$ from $x$. Retain the edges independently with probability $p$, and write $\mathbb{P}_p$ for this law.

The graph $G$ *exhibits uniform percolation at level $p$* if

$$
\lim_{R \to \infty} \, \inf_{x \in V} \, \mathbb{P}_p\bigl(\text{some infinite cluster contains a retained edge of } B(x, R)\bigr) = 1.
$$

The infimum is nondecreasing in $R$, so the limit exists.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Set of infinite clusters](independent-bond-percolation-with-edge-labels/infinite-clusters.md)
- [Ambient distance](independent-bond-percolation-with-edge-labels/ambient-distance.md)

## Sources

- O. Häggström, Y. Peres and R. H. Schonmann, Percolation on transitive graphs as a coalescent process: relentless merging followed by simultaneous uniqueness, in *Perplexing Problems in Probability* (Festschrift for H. Kesten), Progr. Probab. 44, Birkhäuser (1999), 69–90; read in the authors' manuscript of 8 July 1999, <https://www.math.ucla.edu/~rhs/papers/hps.pdf>, Section 2, p. 8, the definition of balls and Definition 2.1, which takes the notion from R. H. Schonmann.
