# Alternating path from a missed vertex

For a subgraph $M$ of a simple graph $G$, a vertex is missed if it lies outside $V(M)$.
When $M$ is a matching, these are exactly the vertices incident to no matched edge. The path
starts at a missed vertex, repeats no vertex, and has an edge in $M$ exactly at the odd
positions, numbered from zero. The empty path at a missed vertex is allowed.

## Sources

- V. V. Vazirani, *A Proof of the MV Matching Algorithm*, [§3, Definition 3.2, pp. 8–9](https://arxiv.org/pdf/2012.03582v1#page=8).
