# Saddle value for the discrete expanding-search game

On a finite rooted binary tree with at least one edge and positive known real lengths, the
hider chooses a leaf to maximize time and the searcher chooses an ancestor-respecting order
of all edges to minimize it. With independent finite mixed actions, the equal-branch-density
leaf law guarantees at least $(\mu+D)/2$ against arbitrary edge orders, including interleaved
ones. Biased depth-first search gives exactly that time against every leaf law. Here $\mu$ is
total length and $D$ is EBD mean root-to-leaf distance. This concerns whole-edge inspections,
not simultaneous partial traversal of several edges.

## Sources

- Alpern and Lidbetter, [arXiv:1608.05390v1](https://arxiv.org/abs/1608.05390v1), 18 August 2016, §4, Theorem 9, p. 8 (restating their 2013 Theorems 18–19). The discrete interleaving and mixed-deviation guarantees are proved here.
