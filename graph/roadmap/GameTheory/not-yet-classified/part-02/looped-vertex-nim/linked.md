# Reachability by steps that stay in a specified live set

For an undirected simple graph $G$, finite label set $S$, and two labels, take the reflexive
transitive closure of adjacency with both endpoints in $S$. For labels of $S$ this is precisely
reachability in its induced graph; adding self loops does not change it.

## Sources

- Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9 (induced components); the live-set representation is used here.
