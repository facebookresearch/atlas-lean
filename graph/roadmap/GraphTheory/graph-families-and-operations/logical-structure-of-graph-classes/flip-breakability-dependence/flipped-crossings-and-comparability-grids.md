# Flipped crossings and comparability grids

Fix integers $r,n\ge 1$ and put $[n]=\{1,\ldots,n\}$. The obstructions of parameters $(r,n)$ are the following simple undirected graphs, up to isomorphism.

A crossing has two sets of roots $a_i,b_j$ and internal vertices $p_{ijt}$ for $i,j\in[n]$ and $1\le t\le r$, all distinct. Start with just the edges of the paths

$$
a_i,p_{ij1},\ldots,p_{ijr},b_j \qquad (i,j\in[n]).
$$

- In the star crossing there are no further edges.
- In the clique crossing make each original root neighborhood a clique.
- In the half-graph crossing join $a_i$ to $p_{i'j1}$ whenever $i\le i'$ and $b_j$ to $p_{ij'r}$ whenever $j\le j'$. There are no further edges in either variant.

The two root sets are layers $0$ and $r+1$, respectively; layer $t$ consists of the vertices $p_{ijt}$ with that value of $t$. A flipped crossing is any flip with these layers as its partition, including the empty flip. All three kinds of flipped crossing are obstructions.

The fourth kind, with no flip, is the comparability grid on $[n]^2$. Distinct pairs are adjacent exactly when one is at most the other in both coordinates. An induced occurrence of an obstruction in a graph $G$ means that some vertex subset of $G$, with all adjacencies and nonadjacencies inherited from $G$, gives that obstruction.

## Depends on

- [Flips on a bounded vertex partition](k-flips.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §1, pp. 7–8 (layers and allowed flips), and §14.1, Definition 14.6 and the following grid description, p. 80. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): §2, the definitions of the three crossings, the comparability grid, the layers and the flipped crossings before Theorem 2.6, p. 1554.
