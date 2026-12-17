# Deleting a vertex turns its surviving neighbors into a clique

For an undirected simple graph $G$ and deleted label $u$, remove all edges at $u$. Distinct
other labels are adjacent if they were adjacent before or were both neighbors of $u$. The
separate game rule retains a self loop at every live vertex.

## Sources

- Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §1, Definition 1 (rewiring upon deletion).
