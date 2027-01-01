# Halted vertices have out-degree zero

Let $M$ be a nondeterministic multi-tape Turing machine, $x$ an input word and
$S:\mathbb N\to\mathbb N$ any space budget. In the [configuration graph](config-graph.md)
of $M$ on $x$ for $S$, every vertex in the halting state has no outgoing edge.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1 (not read; unverified).
  The source gives out-degree one for deterministic machines without treating halting
  configurations separately. The result for halted vertices is derived here.
