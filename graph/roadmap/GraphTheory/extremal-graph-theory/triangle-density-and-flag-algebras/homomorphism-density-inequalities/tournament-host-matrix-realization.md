# A tournament realizing disjoint-copy adjacency matrices

Fix $s\ge 1$, positive integers $r_1,\ldots,r_s$, a finite simple graph $G$, and the family of [symmetrized two-rooted digraphs](symmetrized-necklace-digraphs.md) $F_i^\dagger$ of Chen, Lin, Ma and Wei for these parameters. There exists a single finite tournament $T_G^\star$ with the following property for every $i=1,\ldots,s$.

Let $M_i$ be the matrix indexed by $V(T_G^\star)$ whose $(x,y)$ entry is the conditional homomorphism density of $F_i^\dagger$ with its ordered roots mapped to $x,y$: fix those images and take the fraction of all maps of the remaining vertices that preserve every arc. There is a real number $a_i>0$ such that, after deleting extra all-zero rows and their corresponding columns and relabeling the remaining indices,

$$
M_i=a_i\,A(r_iG).
$$

Here $r_iG$ is the disjoint union of $r_i$ copies of $G$, and its adjacency matrix $A(r_iG)$ has a $1$ for each ordered adjacent pair and a $0$ otherwise. The scalar may depend on $i$. The copies in this statement are copies of **the graph in the matrix**: the host is a tournament, not a disjoint union of tournaments.

## Proof sketch

The construction starts with a transitively ordered copy of the vertices of $G$. For coordinate $i$ it attaches a copy of $F_i^\dagger$ along each edge of $G$ and completes the orientations to a tournament. It takes $r_i$ copies of this block for each $i$ and orients all arcs between blocks according to a common total order. The rooted homomorphism count in §4.2.2 is constant and positive on the required adjacency entries and zero elsewhere.

## Depends on

- [Symmetrized necklace digraphs](symmetrized-necklace-digraphs.md)
- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)
- [Finite simple graph](../../../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Edge weight of a simple graph](../../../random-graphs/graph-limits/adj-weight.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), Definition 4.4 (matrix entries), Lemma 4.6 (simultaneous realization) and §4.2.1–4.2.2 (construction and proof, including Lemmas 4.7–4.8).
