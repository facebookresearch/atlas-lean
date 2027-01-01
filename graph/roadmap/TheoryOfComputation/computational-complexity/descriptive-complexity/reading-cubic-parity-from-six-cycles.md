# Reading cubic parity from six-cycles

In a cubic parity graph, the internal edges of the subdivided copies of $K_4$ are exactly the edges on simple cycles of length six. In each copy choose an arbitrary reference centre and label the port adjacent to it in each opposite pair by $0$ and the other by $1$. Call a matching crossed if it joins opposite bits.

A consistent choice of centres exists exactly when the number of crossed matchings is even. In particular the answer is independent of the reference centres. The query, including rejection of graphs with no presentation, is decidable in polynomial time from the adjacency word.

## Depends on

- [Consistent choices in cubic parity graphs](consistent-choices-in-cubic-parity-graphs.md)
- [Adjacency word](../../complexity-classes/weisfeiler-leman-complexity/matrix-word.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Expansion

Check all ten-vertex components of the marked edges and the external matchings before taking parity. To eliminate a pair of crossings, move one along a chain of incident base edges to the other.

## Sources

Derived here. J. Cai, M. Fürer and N. Immerman, *An optimal lower bound on the number of variables for graph identification*, Combinatorica 12 (1992), 389–410, for the parity construction. The uncoloured formulation here is a variant.
