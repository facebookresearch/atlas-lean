# Moves of the black-white pebble game

Let $V$ be a set of vertices with decidable equality (possibly empty or infinite), and let $G$ be any directed graph on $V$ (a binary adjacency relation on $V$, so cycles, self-loops and multiple sinks are allowed). Call $u$ an immediate predecessor of $v$ when $G$ has an edge $u \to v$. For [configurations](pebble-configuration.md) $P = (B, W)$ and $Q = (B', W')$ (pairs of disjoint finite subsets of $V$), $Q$ follows from $P$ by one **move** in $G$ if there exists a vertex $v \in V$ such that one of the following four rules holds:

1. $v \notin B \cup W$, every immediate predecessor of $v$ lies in $B \cup W$, $B' = B \cup \{v\}$, and $W' = W$: a black pebble is placed on the empty vertex $v$ (in particular, a black pebble may always be placed on an empty source, a vertex with no incoming edge; a vertex with a self-loop cannot receive a black pebble by this rule);
2. $v \in B$, $B' = B \setminus \{v\}$, and $W' = W$: the black pebble on $v$ is removed;
3. $v \notin B \cup W$, $B' = B$, and $W' = W \cup \{v\}$: a white pebble is placed on the empty vertex $v$;
4. $v \in W$, every immediate predecessor of $v$ lies in $B \cup W$, $B' = B$, and $W' = W \setminus \{v\}$: the white pebble on $v$ is removed (in particular, a white pebble may always be removed from a source; a self-loop at $v$ satisfies the predecessor condition because $v \in W \subseteq B \cup W$).

When $V$ is empty, no move exists between any two configurations.

## Remarks

The source's claims beyond the statement above. Nordström (2013), Section 2.3, Definition 2.10, pp. 14-15, states rules (1)-(4) for a directed acyclic graph with a unique sink.

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, pp. 1-63, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Section 2.3, Definition 2.10, rules (1)-(4), pp. 14-15).
