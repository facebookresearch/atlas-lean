# Out-degree bound for a nondeterministic machine

Let $M$ be a nondeterministic multi-tape Turing machine, $x$ an input word and
$S:\mathbb N\to\mathbb N$ any space budget. For each vertex $C$ of the
[configuration graph](config-graph.md) of $M$ on $x$ for $S$, the number of distinct
vertices $C'$ with an edge $C\to C'$ is at most the [branching bound](branching-bound.md)
of $M$, the supremum of the number of actions allowed for a running state and tuple of read
symbols. Both quantities are in $\mathbb N\cup\{\infty\}$.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1 (not read; unverified).
  The source bounds the out-degree by two for nondeterministic machines with two
  transition functions. The upper bound in terms of the branching bound is derived here.
