# Winning by reducing the current heap, then moving

On a finite live set $S$ of an undirected graph with self loops and natural heap sizes $w$,
the player at $u\in S$ chooses a strictly smaller size. If it is positive, the token stays
or follows an edge. A reduction to zero removes $u$, shortcuts its neighbors, and sends the
token to a surviving former neighbor; draining the last vertex wins immediately. Winning
means that a legal move ends the game or leaves the opponent a nonwinning position.

## Sources

- Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §1, Definition 1 (normal-play undirected Vertex Nim).
