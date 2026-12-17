# Watts–Strogatz small-world network model

For integers $n, k$ with $k \ge 1$ and $n > 2k$, and rewiring probability $p \in [0, 1]$, the **Watts–Strogatz model** $\mathrm{WS}(n, 2k, p)$ interpolates between a $2k$-regular ring lattice ($p = 0$) and a randomized sparse graph ($p = 1$) by independently rewiring one endpoint of each clockwise lattice edge with probability $p$.

## Definition

Let $k \ge 1$ and $n > 2k$ be integers, and let $p \in [0, 1]$.

1. Start with the **$2k$-regular ring lattice** $C(n, 2k)$ on vertex set $\mathbb{Z} / n\mathbb{Z}$ in which each vertex $i$ is adjacent to the $2k$ vertices $i \pm 1, i \pm 2, \dots, i \pm k \pmod{n}$. This simple graph has $n$ vertices and $kn$ edges.
2. Process the $kn$ clockwise edges $\{i, (i + r) \bmod n\}$ ($i \in \mathbb{Z}/n\mathbb{Z}$, $1 \le r \le k$) in a fixed order. Independently with probability $p$, replace the endpoint $(i + r) \bmod n$ by a vertex $j$ chosen uniformly at random among all vertices of $\mathbb{Z}/n\mathbb{Z} \setminus \{i\}$ not already adjacent to $i$ in the current graph (if $i$ is already adjacent to all other vertices, keep the edge unchanged); with probability $1 - p$, keep the edge unchanged.

The resulting simple graph $\mathrm{WS}(n, 2k, p)$ always has exactly $kn$ edges (mean degree $2k$), no self-loops, and no parallel edges. In the closely related **Newman–Watts shortcut variant**, no lattice edges are removed; instead, for each of the $kn$ lattice edges, independently with probability $p$, a shortcut edge is added between two independent uniformly random distinct vertices, guaranteeing connectivity for every realization.

## Depends on

None. The construction is defined directly on the cyclic vertex set $\mathbb{Z}/n\mathbb{Z}$.

## Proof depends on

None.

## Sources

- D. J. Watts and S. H. Strogatz, ["Collective dynamics of 'small-world' networks"](https://doi.org/10.1038/30918), *Nature* 393 (1998), 440–442, Figure 1.
- M. E. J. Newman and D. J. Watts, ["Renormalization group analysis of the small-world network model"](https://doi.org/10.1016/S0375-9601(99)00757-4), *Physics Letters A* 263 (1999), no. 4–6, 341–346.
- M. E. J. Newman, [*Networks: An Introduction*](https://doi.org/10.1093/acprof:oso/9780199206650.001.0001), Oxford University Press, 2010, Section 15.1.
