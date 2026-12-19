# Separation of pairs in a common bag

For each integer $k\ge 2$ there are real constants $U,c>0$ with the following property.

Let $G$ be a finite connected simple graph on a vertex set $V$ with at least two
vertices and positive real edge lengths. Take any finite rooted tree with bags
$B_i \subseteq V$ of size at most $k$, one for each node $i$. The bags cover $V$,
each edge has both ends in some bag, and for each vertex the nodes whose bags
contain it induce a connected subtree. Empty bags are allowed.
Write $d(x,y)$ for the infimum of the sums of edge lengths along simple paths
from $x$ to $y$, including the empty path of length zero from $x$ to itself.

There are an integer $n\ge 0$ and a single map $\Psi:V\to\mathbb R^n$ satisfying

$$
\|\Psi(x)-\Psi(y)\|_1\le U d(x,y) \qquad (x,y\in V)
$$

and, for every node $i$,

$$
c d(x,y)\le \|\Psi(x)-\Psi(y)\|_1 \qquad (x,y\in B_i).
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

Separate the count of active scales of a bag, the sampling estimate away from
the parent interface and the averaged realization of the resulting separation
bounds. These are the scale and sampling steps before the finite cut coordinates.

## Sources

- TreewidthL1, [`cobag_embedding`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/CobagEmbedding.lean#L10-L138), [`walkLength and shortestPathDistance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Model.lean#L12-L17), [`active_card, inactive_far and small_scale_active`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/CobagScales.lean#L97-L139), [`averaged_origin_realization`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/CobagNoise.lean#L131-L203), [`graph_cobag_sampler`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/CobagNoise.lean#L565-L610).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
