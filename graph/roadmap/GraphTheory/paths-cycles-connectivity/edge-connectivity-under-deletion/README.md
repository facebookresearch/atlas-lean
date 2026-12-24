# Edge connectivity under deletion

For a simple graph $G$ and $k$ a natural number or infinity, $G$ is $k$-edge-connected if, for every set of fewer than $k$ unordered vertex pairs, deleting the corresponding edges leaves every pair of vertices joined by a walk. Deleting a nonedge has no effect. For $k=0$ the deletion condition is vacuous; for $k=\infty$ it tests every finite deletion. A graph with at most one vertex satisfies the property for every $k$.

## Idea

For $k=1$ only deletion of the empty set is tested. Increasing $k$ measures resilience to losing edges, not vertices: every vertex is still present in the graph after a deletion.

## Statements

- [Reachability after fewer than a given number of edge deletions](reachability-after-fewer-than-a-given-number-of.md)
