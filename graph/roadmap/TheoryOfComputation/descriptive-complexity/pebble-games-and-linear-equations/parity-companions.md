# Parity companions of a multigraph

Fix a finite loop-free multigraph $K$ with a distinguished vertex $v_1$. Write $E(v)$ for the set of incident edges, keeping parallel edges distinct. The two colored companion graphs each have an edge color for each edge $e$, shared by two vertices $e^0,e^1$, and a vertex color for each vertex $v$, shared by the vertices $v^S$ indexed by subsets $S\subseteq E(v)$.

In the first companion the allowed sets $S$ have even size at every $v$. The second uses odd sets at $v_1$ and even sets elsewhere. For every allowed $S$ and $e\in E(v)$, the vertex $v^S$ is adjacent to $e^1$ if $e\in S$ and to $e^0$ otherwise. There are no other edges. Positions on these colored graphs must preserve the vertex colors as well as equality and adjacency.

## Depends on

- [Local isomorphisms of pebbled positions](local-isomorphism.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.2, construction on pp. 37–38.
