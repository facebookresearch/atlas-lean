# Symmetrized necklace digraphs

Given a finite digraph $F$ with distinct ordered roots $z,w$, form $F^\dagger$ from two disjoint copies of $F$: identify $z$ of the first copy with $w$ of the second and $w$ of the first with $z$ of the second. These two vertices, in the first copy's order, are its roots. Interchanging the copies interchanges the roots without reversing any arcs.

For an integer $\ell\ge 3$, the necklace $D_{\ell,F^\dagger}$ has $\ell$ cyclically ordered vertices $v_1,\ldots,v_\ell$. Glue a fresh copy of $F^\dagger$ to each consecutive pair by identifying its first root with $v_j$ and its second with $v_{j+1}$, where $v_{\ell+1}=v_1$. No other vertices are identified and no further arcs are added.

## Beads for the tournament reduction

Fix a positive integer $s$. The construction of Chen, Lin, Ma and Wei takes a sufficiently large $m>100s$ and a tournament $F_0$ on $\{1,\ldots,m\}$ with three properties: every in-degree and out-degree is at most $2m/3$; there are no two disjoint sets of $\sqrt m$ vertices with all arcs directed from the first to the second; and every set of at least $2m/13-\sqrt m$ vertices contains a directed cycle. One may take $m$ to be a sufficiently large square. Lemma 4.2 guarantees such a choice.

Choose integers $k_i$ with $2m/3+2<k_i<5m/6$ for $1\le i\le s$ and $k_i>k_{i+1}+1$ for $i<s$. For $F_i$, keep a copy of $F_0$ and add two nonadjacent roots $z_i,w_i$. For $v\le k_i$ add $z_i\to v\to w_i$; for $v>k_i$ add $w_i\to v\to z_i$. The necklaces used in the reduction are $D_{\ell,F_i^\dagger}$ for $\ell=4,8,12$. The choice of beads depends on $s$, not on the reciprocal integers that the reduction will represent.

## Depends on

- [Tournament](../../../directed-graphs/tournaments-and-score-sequences/is-tournament.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), Definition 4.1 (cyclic gluing), Lemma 4.2 and §4.1.2 (the rooted digraphs and their symmetrization).
