# A map controlling both distances to one bag

For each integer $k\ge 2$ there are real constants $A,a>0$ with the following property.

Let $G$ be a finite connected simple graph on a vertex set $V$ with at least two
vertices and positive real edge lengths. Take any finite rooted tree with bags
$B_i \subseteq V$ of size at most $k$, one for each node $i$. The bags cover $V$,
each edge has both ends in some bag, and for each vertex the nodes whose bags
contain it induce a connected subtree. Require every bag to be nonempty.
Write $d(x,y)$ for the infimum of the sums of edge lengths along simple paths
from $x$ to $y$, including the empty path of length zero from $x$ to itself.
For $x\in V$ set $d(x,B_i)=\min_{z\in B_i}d(x,z)$.

There are an integer $m\ge 0$ and a map $\Phi:V\to\mathbb R^m$ such that for
all $x,y\in V$,

$$
\|\Phi(x)-\Phi(y)\|_1 \le A d(x,y),
$$

and for each such pair there is a node $i$ for which both inequalities hold:

$$
a d(x,B_i)\le \|\Phi(x)-\Phi(y)\|_1,\qquad
a d(y,B_i)\le \|\Phi(x)-\Phi(y)\|_1.
$$

The norm $\|\cdot\|_1$ is the sum of absolute coordinate values, zero in dimension zero.

## Depends on

- [Tree-decomposition](tree-decomposition.md)
- [Width at most $k$](has-width-at-most.md)
- [Weighted length of a walk](../../paths-cycles-connectivity/walks-and-paths/walk-length.md)

## Proof depends on

- [The weighted simple-path metric and its attainment](weighted-simple-path-metric.md)
- [Finite cut distances as sums of absolute coordinate differences](finite-cut-coordinates.md)

## Expansion

Separate the construction of the random functions for distances to bags from
the lower estimate at the join of two paths from the root. The latter needs
one estimate for each endpoint at the same node.

## Sources

- TreewidthL1, [`anchor_common_bag_embedding`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/AnchorEmbedding.lean#L241-L291), [`bagDistance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Anchors.lean#L406-L413), [`walkLength and shortestPathDistance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Model.lean#L12-L17), [`graph_ordinary_noise`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/LaunchNoise.lean#L814-L842), [`join_lower`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/AnchorEmbedding.lean#L196-L239).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
