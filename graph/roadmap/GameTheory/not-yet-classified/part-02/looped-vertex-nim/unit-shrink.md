# Draining a unit vertex removes exactly one member of its unit component

For a finite live board in an undirected fully looped graph with natural heaps, let $u$ be the
live unit vertex being drained and $v$ a distinct live neighbor of weight one. After the move
to $v$ and the shortcut operation, its unit component is the old component of $u$ minus $u$. No
connectivity of the ambient graph is needed for this local statement.

## Sources

- Duchêne and Renault, [*Vertex Nim played on graphs*](https://arxiv.org/abs/1208.0722v1), August 3, 2012, §4, proof of Proposition 9 (unit-component induction); the set equality is proved here.
