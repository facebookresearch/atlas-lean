# Invasion cluster of a vertex

Let $G$ be an infinite, connected, locally finite simple graph with edge set $E$, let $u : E \to [0,1]$ be injective, and let $x$ be a vertex. Define finite sets of edges $I_1(x) \subset I_2(x) \subset \cdots$ as follows.

- $I_1(x) = \{e\}$, where $e$ has the smallest label $u(e)$ among the edges incident to $x$.
- $I_{i+1}(x) = I_i(x) \cup \{e\}$, where $e$ has the smallest label among the edges that are not in $I_i(x)$ and share an endpoint with an edge of $I_i(x)$.

Each choice is possible and unique, because the graph is infinite, connected and locally finite and the labels are distinct. The *invasion cluster* of $x$ is the infinite set of edges

$$
I_\infty(x) = \bigcup_{i \ge 1} I_i(x).
$$

In the common-label coupling on $G$, regarded as a [labelled bond graph](labelled-independent-bond-law.md) with one label for each edge, the labels $U_e$ are almost surely pairwise distinct, so almost surely the invasion cluster of every vertex is defined with $u(e) = U_e$.

## Depends on

- [Independent bonds with separate edge labels](labelled-independent-bond-law.md)
- [Uniform labels for all bonds](independent-bond-percolation-with-edge-labels/uniform-label-law.md)
- [Locally finite](independent-bond-percolation-with-edge-labels/locally-finite.md)

## Sources

- O. Häggström, Y. Peres and R. H. Schonmann, Percolation on transitive graphs as a coalescent process: relentless merging followed by simultaneous uniqueness, in *Perplexing Problems in Probability* (Festschrift for H. Kesten), Progr. Probab. 44, Birkhäuser (1999), 69–90; read in the authors' manuscript of 8 July 1999, <https://www.math.ucla.edu/~rhs/papers/hps.pdf>, Section 3, p. 10, which refers to J. T. Chayes, L. Chayes and C. M. Newman, The stochastic geometry of invasion percolation, Commun. Math. Phys. 101 (1985), 383–407, for the general theory.
