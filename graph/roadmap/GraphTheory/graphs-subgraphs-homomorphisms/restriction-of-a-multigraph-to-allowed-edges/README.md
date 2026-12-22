# Restriction of a multigraph to allowed edges

Given a graph with labelled edges and a set $S$ of permitted edge labels, its restriction keeps all vertices and intersects the edge set with $S$. An edge links a pair in the restriction exactly when it belongs to $S$ and links that pair in the original graph.

## Idea

A vertex that loses every incident edge still belongs to the restricted graph. This distinguishes restriction of edges from deletion of vertices.

## Statements

- [Keeping edges from a specified set](keeping-edges-from-a-specified-set.md) (`Graph.restrict`)

## In Mathlib

- [Removing a specified set of unordered edges from a simple graph (`SimpleGraph.deleteEdges`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/DeleteEdges.lean#L43 "SimpleGraph.deleteEdges").
