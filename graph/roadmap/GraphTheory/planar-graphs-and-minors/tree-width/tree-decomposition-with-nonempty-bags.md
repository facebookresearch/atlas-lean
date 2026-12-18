# A tree-decomposition with no empty bags

Let $G$ be a nonempty finite connected simple graph and $k\ge 0$ an integer.
Suppose $G$ has a tree-decomposition with bags of size at most $k$: a finite tree
indexes bags covering the vertices, both ends of every edge occur together in
some bag, and the nodes containing each vertex induce a connected subtree.
Then $G$ has such a decomposition with every bag nonempty.

## Depends on

- [Tree-decomposition](tree-decomposition.md)

## Proof depends on

None.

## Sources

- TreewidthL1, [`HasTreeDecomposition`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Model.lean#L19-L25), [`nonempty_tree_decomposition`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Main.lean#L11-L61).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
