# Outcome classification for finite connected fully looped Vertex Nim

On a nonempty finite connected undirected graph, give each vertex a loop and a positive integer
heap and choose any starting vertex $u$. If every heap is one, the next player wins exactly
when the full vertex count is odd. Otherwise a current heap of at least two wins; a current
heap of one wins exactly when its component in the subgraph induced by the unit heaps has even
size. The moves reduce before moving, with clique shortcuts on deletion and last move winning.

## Sources

- Eric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), v1, August 3, 2012, §4, Proposition 9, p. 7 (classification in the proof, not the algorithmic running-time bound).
