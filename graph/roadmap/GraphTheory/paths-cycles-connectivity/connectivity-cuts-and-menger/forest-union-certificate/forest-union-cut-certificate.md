# Successive maximal forests preserve every cut up to the threshold

In a finite
undirected multigraph on $n\ge1$ vertices, take a maximal spanning forest of the remaining
edges at each step. For every $k\ge0$ their first $k$ layers form a spanning subgraph with at
most $k(n-1)$ edges. Each cut keeps all its original edge labels or keeps at least $k$ of
them. In particular every cut of size at most $k$ is unchanged. For any family of shores,
the minimum cut sizes agree after capping at $k$; taking nontrivial shores gives the global
bound and taking shores separating two vertices gives the local bound. A forest is specified
by the requirement that every selected edge is a bridge of its spanning restriction.

## Sources

- G. Bezdrighin et al., *Deterministic Distributed Sparse and Ultra-Sparse Spanners and Connectivity Certificates*, [Appendix G, p. 29](https://arxiv.org/pdf/2204.14086v2#page=29), for the per-cut guarantee and the forest edge bound. Here loops and parallel edges are allowed, as is $k=0$; the minimum over an empty family of shores is taken to be zero.
- K. Kawarabayashi and M. Thorup, *Deterministic Edge Connectivity in Near-Linear Time*, [§6.2, p. 38](https://arxiv.org/pdf/1411.5123v5#page=38), for the maximal-forest construction attributed to Nagamochi and Ibaraki in the simple-graph setting.
