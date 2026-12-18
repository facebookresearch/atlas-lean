# Good solutions in tuple coordinates

The normalization problem for lifted solutions is to pass from set weights to tuple entries indexed by $\bar a,\bar b$ via $p=\{(a_i,b_i):i\}$. In the real case, organize the induced partitions under replacements in a single coordinate, and, for the integer level, replacements along an edge. Track where the original entries were positive. In the Boolean case, track the support instead of its size and distinguish adjacency from adjacency in the loop-free complement. These separate lifting arguments supply the partitions used to choose the next move.

## Depends on

- [Continuity and adjacency equations for graph isomorphism](../isomorphism-equations.md)
- [Boolean isomorphism equations at integer and intermediate levels](../boolean-isomorphism-levels.md)
- [Local isomorphisms of pebbled positions](../local-isomorphism.md)

## Proof depends on

- [Level-two compatibility forces local-isomorphism support](positive-support.md) — for the real integer-level lifting in Corollary 5.11.

## Sources

- M. Grohe and M. Otto, “Pebble games and linear equations”, *Journal of Symbolic Logic* **80** (2015), 797–844 ([published paper](https://doi.org/10.1017/jsl.2015.28)); [arXiv v3](https://arxiv.org/abs/1204.1990v3), §5.1.2, Definitions 5.4, 5.7, Corollaries 5.8, 5.11; §5.3, Definition 5.22 and Lemmas 5.23–5.24.
