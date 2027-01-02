# Reachable vertices of out-degree zero are halted

Let $M$ be a multi-tape Turing machine with exactly one action for each running state and
tuple of input and work symbols, including blanks. Fix an input $x$ and a function
$S:\mathbb N\to\mathbb N$. Suppose every computation path of $M$ on $x$ visits at most
$S(|x|)$ distinct work-tape cells in total, counting cells on different tapes separately.

Let $C_0$ and $C$ be vertices of the [configuration graph](config-graph.md) of $M$ on $x$
for $S$. Suppose $C_0$ is the [start configuration](start-configuration.md) and there is a
directed path, possibly of length zero, from $C_0$ to $C$. If $C$ has no outgoing edge,
then its state is the halting state.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1 (not read; unverified).
  The source gives out-degree one for a deterministic machine on the graph of reachable
  configurations. The conclusion that reachable vertices of out-degree zero are halted
  is derived here.
