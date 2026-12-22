# Reachability after fewer than a given number of edge deletions

For a simple graph $G$ and $k$ a natural number or infinity, $G$ is $k$-edge-connected if, for every set of fewer than $k$ unordered vertex pairs, deleting the corresponding edges leaves every pair of vertices joined by a walk. Deleting a nonedge has no effect. For $k=0$ the deletion condition is vacuous; for $k=\infty$ it tests every finite deletion. A graph with at most one vertex satisfies the property for every $k$.

Source: Mathlib, [`SimpleGraph.IsEdgeConnected`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Connectivity/EdgeConnectivity.lean#L37 "SimpleGraph.IsEdgeConnected").
