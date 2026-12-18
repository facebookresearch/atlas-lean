# The weak pebble game without counting

For $k\ge2$ and finite simple graphs $G,H$, the position $p$ is initially empty and has at most $k-1$ vertex pairs. At capacity Spoiler first designates a pair $(a,b)\in p$ to remove. Spoiler chooses a new vertex in either graph; Duplicator responds with a vertex in the other, giving a pair $(a',b')$. When an old pair was designated, the response must satisfy $aa'\in E(G)$ if and only if $bb'\in E(H)$.

Delete the designated pair, if any, and add $(a',b')$. Duplicator loses if there is no legal response or this **resulting** position is not a local isomorphism. Write $G\equiv_L^{<k}H$ if Duplicator can continue indefinitely. No bijection of the two universes is requested.

## Depends on

- [Local isomorphisms of pebbled positions](local-isomorphism.md)
- [Finite simple graphs](../../complexity-classes/weisfeiler-leman-complexity/graph.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.3, p. 48, four rules preceding Theorem 5.20.
