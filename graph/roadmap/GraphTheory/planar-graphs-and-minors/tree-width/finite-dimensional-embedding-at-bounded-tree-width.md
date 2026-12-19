# Bounded-treewidth graph metrics in finite-dimensional ℓ₁

For every integer $k\ge 2$ there is a real constant $C\ge 1$ depending only on $k$
with the following property.

Let $G$ be a nonempty finite connected simple graph on $V$ with a tree-decomposition
of width at most $k-1$. Thus a finite tree indexes bags of size at most $k$ that
cover $V$, every edge has both ends in some bag, and for each vertex the nodes
whose bags contain it induce a connected subtree.

Give the edges arbitrary positive real lengths.
Write $d(x,y)$ for the infimum of the sums of edge lengths along simple paths
from $x$ to $y$, including the empty path of length zero from $x$ to itself.
There are an integer $m\ge 0$ and a map $F:V\to\mathbb R^m$ such that

$$
d(x,y)\le \|F(x)-F(y)\|_1 \le C d(x,y) \qquad (x,y\in V).
$$

The norm $\|\cdot\|_1$ is the sum of absolute coordinate values, zero in dimension zero.
The graph may have just one vertex.

## Depends on

- [Tree-decomposition](tree-decomposition.md)
- [Width at most $k$](has-width-at-most.md)
- [Tree-width at most $k$](has-treewidth-at-most.md)
- [Weighted length of a walk](../../paths-cycles-connectivity/walks-and-paths/walk-length.md)

## Proof depends on

- [The weighted simple-path metric and its attainment](weighted-simple-path-metric.md)
- [A tree-decomposition with no empty bags](tree-decomposition-with-nonempty-bags.md)
- [Separation of pairs in a common bag](separation-within-bags.md)
- [A map controlling both distances to one bag](control-by-a-common-bag.md)
- [From common-bag estimates to a bound for all pairs](common-bag-distance-comparison.md)

## Sources

- TreewidthL1, [`MainStatement and its definitions`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Model.lean#L12-L39), [`main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Main.lean#L135-L184), [`l1Append and l1Append_norm_sub`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Main.lean#L70-L81), [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/089.md), [Comparison statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.lean#L12-L44).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
