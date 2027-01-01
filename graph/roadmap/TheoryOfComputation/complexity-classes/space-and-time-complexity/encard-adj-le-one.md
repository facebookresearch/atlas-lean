# Out-degree bound for a deterministic machine

Let $M$ be a multi-tape Turing machine whose transition relation allows exactly one action
for each running state and tuple of input and work symbols, including blanks. For every
input $x$ and every $S:\mathbb N\to\mathbb N$, each vertex of the
[configuration graph](config-graph.md) of $M$ on $x$ for $S$ has at most one outgoing
neighbour, whether or not the vertex is reachable from the start.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1 (not read; unverified).
  The source gives out-degree one for a deterministic machine on the graph of reachable
  configurations. The upper bound of one for all configurations using at most $S(|x|)$
  work-tape cells is derived here.
