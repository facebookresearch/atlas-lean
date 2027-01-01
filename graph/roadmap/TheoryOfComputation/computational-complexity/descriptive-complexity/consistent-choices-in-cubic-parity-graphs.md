# Consistent choices in cubic parity graphs

Take a nonempty connected finite simple graph in which every vertex has three neighbours. Replace each vertex by a copy of $K_4$ with each edge subdivided once. Call the four original vertices centres and the six subdivision vertices ports. The ports of opposite edges (edges with no common endpoint) form a pair. Assign the three pairs bijectively to the three incident base edges. Along each base edge connect the assigned pairs by either of the two perfect matchings, with no other edges added. Forget all auxiliary data. The result is a simple cubic graph.

The Boolean query asks whether the input admits such a presentation together with a choice of one centre in each copy such that the three ports adjacent to each chosen centre are matched to selected ports at the other ends. Here a port is selected exactly when adjacent to a chosen centre in its copy. Reject inputs with no such presentation. This is an isomorphism-invariant query on uncoloured graphs.

## Depends on

- [Finite simple graphs](../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Subcubic graphs](../../complexity-classes/weisfeiler-leman-complexity/subcubic-graphs.md)
- [Logics capturing PTIME on a class of structures](logics-capturing-ptime.md)

## Proof depends on

None.

## Expansion

Compare this choice of encoding with the query credited to Cai, Fürer and Immerman. Distinguish ports at the two ends of an edge from the shared edge vertices of the [coloured companions](pebble-games/cfi-companions.md).

## Sources

J. Cai, M. Fürer and N. Immerman, *An optimal lower bound on the number of variables for graph identification*, Combinatorica 12 (1992), 389–410, for the parity construction. The uncoloured formulation here is a variant.
