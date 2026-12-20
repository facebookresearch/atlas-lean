# Keeping edges from a specified set

Given a graph with labelled edges and a set $S$ of permitted edge labels, its restriction keeps all vertices and intersects the edge set with $S$. An edge links a pair in the restriction exactly when it belongs to $S$ and links that pair in the original graph.

Source: Mathlib, [`Graph.restrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Graph/Delete.lean#L38 "Graph.restrict").
