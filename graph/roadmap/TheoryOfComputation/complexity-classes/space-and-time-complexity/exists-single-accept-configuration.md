# Acceptance by reachability of a single configuration

Let $M$ be a nondeterministic multi-tape Turing machine with a finite set of states and
alphabet $\{0,1\}$. Suppose it decides a language $L$ of bitstrings in
[time $t$](../time-and-space-complexity-classes/ntmdecides-in-time.md) and
[space $S$](../time-and-space-complexity-classes/ntmdecides-in-space.md), where
$t,S:\mathbb N\to\mathbb N$ and $S(n)\ge\lceil\log_2 n\rceil$ for $n\ge1$.
There is no logarithmic condition at $n=0$. Decision means that on each input $x$:

- every computation path with at least $t(|x|)$ steps ends halted, and every computation
  path visits at most $S(|x|)$ distinct work-tape cells in total;
- $x\in L$ exactly when some computation path ends halted with output the single bit $1$.

Show that there exist a nondeterministic multi-tape machine $M'$ over the bits with finitely
many states, a function $t':\mathbb N\to\mathbb N$ and $c\in\mathbb N$ with the following
properties. Write $B(n)=cS(n)+c$.

- If $M$ permits exactly one action for every running state and tuple of read symbols, then
  so does $M'$.
- $M'$ decides $L$ in time $t'$ and space $B$ in the same sense.
- For every input $x$ and every computation path of $M'$ on $x$, the path ends halted with
  output the single bit $1$ if and only if its last configuration, with output omitted, is
  the [accepting configuration](accept-configuration.md): halted, with blank work tapes and
  the input and work heads all at position $0$.
- For every input $x$, $x\in L$ if and only if the [configuration graph](config-graph.md)
  of $M'$ on $x$ for $B$ contains both the [start configuration](start-configuration.md)
  and the accepting configuration as vertices and has a directed path from the former to
  the latter.

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
  2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Section 4.1 (not read; unverified).
  In the source, the modified machine erases its work tapes before halting and the graph
  contains only reachable configurations. The source does not prove that $M'$ can also
  put all heads at position $0$ on acceptance, preserve determinism or decide $L$ in
  time $t'$ and space $cS(n)+c$, or that the path criterion holds for the graph on all
  configurations within this space bound.
