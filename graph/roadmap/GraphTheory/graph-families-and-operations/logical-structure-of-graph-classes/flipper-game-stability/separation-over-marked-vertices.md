# Separation by flips over marked vertices

In a simple undirected graph $G$, mark a finite set $S\subseteq V(G)$. Put each
marked vertex in its own singleton part. Group the other vertices by their sets
of neighbors in $S$. An *$S$-flip* is a flip on this partition: choose unordered
pairs of parts, allowing equal parts, and toggle adjacency between distinct
vertices exactly for the chosen pairs.

For $r\in\mathbb N$, two sets $A,B\subseteq V(G)$ are *$r$-separated over $S$*
if one $S$-flip of $G$ has no path of length at most $r$ from $A$ to $B$.
The same flip must work for all pairs of endpoints. Paths of length zero count.
For single vertices use their singleton sets.

## Depends on

- [Flips on a bounded vertex partition](../flip-breakability-dependence/k-flips.md)

## Proof depends on

None.

## Sources

- Gajarský et al., [*Flipper games for monadically stable graph classes*](https://arxiv.org/pdf/2301.13735v2), full version, §2.2, p. 12, and §2.4, pp. 13–14.
- Gajarský et al., [*Flipper Games for Monadically Stable Graph Classes*](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), ICALP 2023, §3.1, Definition 9, p. 128:10.
