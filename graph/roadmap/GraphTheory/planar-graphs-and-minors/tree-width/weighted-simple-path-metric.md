# The weighted simple-path metric and its attainment

Let $G$ be a finite connected simple graph with a positive real length on each
edge. Write $d(x,y)$ for the infimum of the sums of edge lengths along simple paths
from $x$ to $y$, including the empty path of length zero from $x$ to itself.

Then $d$ is a metric on the vertices: it is nonnegative and symmetric, vanishes
exactly on equal arguments and satisfies the triangle inequality. For every pair
$x,y$ of vertices there is a simple path from $x$ to $y$ of length $d(x,y)$.
This includes a graph with a single vertex.

## Depends on

- [Weighted length of a walk](../../paths-cycles-connectivity/walks-and-paths/walk-length.md)

## Proof depends on

None.

## Sources

- TreewidthL1, [`walkLength and shortestPathDistance`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/Model.lean#L12-L17), [`shortestPathDistance_metric`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/TreewidthL1/WeightedPaths.lean#L135-L154).
- [Verification configuration for `main_theorem`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoundedTreewidthL1.json) at the same revision.
