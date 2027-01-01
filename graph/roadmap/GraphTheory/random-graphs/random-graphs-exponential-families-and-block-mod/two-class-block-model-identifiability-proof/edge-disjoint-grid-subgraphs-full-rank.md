# Three edge-disjoint grid subgraphs with full-rank conditional matrices

Consider a random graph model with $r$ node classes in which, given the classes of all nodes, the edges are independent and the edge between two nodes is present with a probability depending only on their two classes. For a graph $H$ on a set of nodes, let its conditional matrix have rows indexed by the class assignments of the nodes and columns by the subgraphs of $H$, the entry being the probability of observing exactly that subgraph of $H$ given the assignment.

Suppose that for some $m \ge 1$ the $r^m \times 2^{\binom m2}$ conditional matrix of the complete graph $K_m$ has rank $r^m$. Label $n = m^2$ nodes by the points $(i, j)$ of an $m \times m$ grid, and let $G_1$, $G_2$ and $G_3$ be the unions over $j = 1, \dots, m$ of the complete graphs on the rows $\{(j, i) : 1 \le i \le m\}$, on the columns $\{(i, j) : 1 \le i \le m\}$ and on the diagonals $\{(i, 1 + ((i + j - 1) \bmod m)) : 1 \le i \le m\}$ of the grid. Then $G_1$, $G_2$ and $G_3$ are pairwise edge-disjoint subgraphs of $K_n$, and the conditional matrix of each $G_t$ has rank $r^n$: with suitably ordered rows and columns it is the $m$-fold Kronecker product of the conditional matrix of $K_m$ (Allman, Matias and Rhodes 2009, Lemma 16).

## Depends on

- [Edge factor of a block-model labeling](../sbm-edge-weight.md): each entry is the product of the edge factors restricted to pairs in $H$

## Sources

- E. S. Allman, C. Matias and J. A. Rhodes, Identifiability of parameters in latent structure models with many observed variables, Ann. Statist. 37 (2009), 3099–3132; arXiv:0809.5032, Section 8, proof of Theorem 7, Lemma 16 and its proof, equation (9). <https://arxiv.org/abs/0809.5032>
