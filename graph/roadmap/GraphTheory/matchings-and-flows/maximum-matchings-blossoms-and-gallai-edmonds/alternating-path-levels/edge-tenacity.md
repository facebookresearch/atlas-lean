# Tenacity of a matching-search edge

For a subgraph $M$ of a simple graph $G$, assign a value to every pair of vertices $u,v$.
If $uv\in E(M)$, the value is one plus the sum of their odd levels; otherwise it is one plus
the sum of their even levels. When $M$ is a matching and $uv\in E(G)$, this is the tenacity
of the edge, including when it is a bridge of the alternating-path search.

## Sources

- V. V. Vazirani, *A Proof of the MV Matching Algorithm*, [§3, Definition 3.6, p. 10](https://arxiv.org/pdf/2012.03582v1#page=10).
