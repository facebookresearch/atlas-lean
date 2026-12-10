# A nonbacktracking closed walk contains a cycle

Let $v_0,v_1,\dots,v_m$ be the vertices in order along a closed walk of positive length $m$ in a finite simple graph. Thus $v_m=v_0$. Suppose the walk never reverses an edge at an interior step: $v_{i-1}\ne v_{i+1}$ for $1\le i<m$. The subgraph formed by the edges traversed by the walk contains a cycle. The condition does not compare the last edge with the first edge.

## Depends on

- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md)

## Proof depends on

- Choose a repeated vertex with the smallest positive gap between its two occurrences. For a simple graph, adjacency excludes a gap of one, and the interior nonbacktracking condition excludes a gap of two. The intervening vertices are distinct by minimality.

## Sources

- G. Evans, [*MA32410: Graphs and Networks*](https://users.aber.ac.uk/dfe/MA32410/notes/MA32410_module_notes_2025-26.pdf), Aberystwyth University, 2025–26, Definition 3.16 and Theorem 3.17(2) with its proof. Apply the theorem to the subgraph consisting of the walk's vertices and edges. In a simple graph, the notes' prohibition of identical consecutive undirected edges is the interior-step condition above.
