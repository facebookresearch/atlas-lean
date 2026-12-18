# Prepatterns on an insulator and prepattern-free classes

In an insulator in a simple undirected graph $G$, let $C_i$ denote the union of the cells of column $i$, with columns in index order. For an integer $t\ge 1$ a prepattern of order $t$ means either of the following configurations. All adjacency tests are in $G$, before flipping.

- **Two column sequences.** Choose two increasing sequences $I,J$ of $t$ column indices each, not required to be disjoint. For each side $a=1,2$ fix a quantifier-free graph formula $\alpha_a(x;y,z)$, a vertex $s_a$ and a test, either emptiness or nonemptiness. For a vertex $w$, apply test $a$ in column $l$ to $\{x\in C_l:G\models\alpha_a(x;w,s_a)\}$. For each $(i,j)\in I\times J$ there must be a vertex $w_{ij}$ for which the first passing column of $I$ under test $1$ is $i$ and the first passing column of $J$ under test $2$ is $j$.
- **One column sequence.** Choose an increasing sequence $I$ of $t$ column indices. There are vertices $c_j\in V(G)$ and $b_{ij}\in C_i$ for $i\in I$ and $1\le j\le t$, and one comparison from $=,\ne,\le,<,\ge,>$. For every $i\in I$ and $1\le j,j'\le t$, the vertices $c_j$ and $b_{ij'}$ are adjacent exactly when $j$ and $j'$ satisfy that comparison, in that order.

A graph class is prepattern-free if for every pair of positive bounds $k,h$ some $t\ge 1$ excludes both configurations of order $t$ on every insulator of cost at most $k$ and height at most $h$ in every graph of the class.

## Depends on

- [Ordered and orderless insulators in a graph](grids-for-graph-insulation.md)
- [Quantifier-free formulas](../../../../Logic/first-order-logic/automated-deduction/is-quantifier-free.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §4, p. 15 (sequences and formula notation), and §6, Definitions 6.1–6.4, pp. 23–24. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): §3, p. 1556, which describes prepatterns and prepattern-free classes informally and defers their definitions to the full version.
