# Reachability by a walk shorter than the vertex count

In a finite simple undirected graph with an explicit vertex list and decidable equality and adjacency, two vertices are connected exactly when some walk between them has fewer edges than the graph has vertices.

## Idea

Testing one length at a time gives a finite search only if we know when to stop. Here the number of vertices supplies that limit. The test includes length zero, so it also covers a vertex connected to itself.

## Statements

- [Reachability by a walk shorter than the vertex count](reachability-by-a-walk-shorter-than-the-vertex-count.md)

## Background

- [Enumerating graph walks of a prescribed length](../enumerating-graph-walks-of-a-prescribed-length/README.md)
