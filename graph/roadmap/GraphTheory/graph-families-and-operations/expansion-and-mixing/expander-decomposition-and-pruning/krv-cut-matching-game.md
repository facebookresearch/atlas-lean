# The Khandekar-Rao-Vazirani cut-matching game

Fix an even $n\ge2$ and a vertex set $V$ with $|V| = n$. The *cut-matching game* is played for $T$ rounds between a *cut player* and a *matching player*, starting from the edgeless multigraph $H_0 = (V, \emptyset)$. In round $t \in \{1, \dots, T\}$:

1. the cut player, seeing $H_{t-1}$, chooses a bisection $(S_t, V \setminus S_t)$ with $|S_t| = n/2$;
2. the matching player chooses an arbitrary perfect matching $M_t$ between $S_t$ and $V \setminus S_t$;
3. $H_t = H_{t-1} + M_t$ (edges are added with multiplicity, with distinct labels for distinct rounds, even when they join the same pair of vertices). Every run has finitely many edges and counts parallel edges separately.

The *edge expansion* of a multigraph $H$ on $V$ is $h(H) = \min_{\emptyset \ne S \subseteq V, \, |S| \le n/2} |E_H(S, V \setminus S)| / |S|$. The cut player wins after $T$ rounds with expansion target $\gamma > 0$ if $h(H_T) \ge \gamma$, whatever the matching player does. For fixed strategies and an input graph, routing the prescribed pairs at congestion $\kappa$ requires $\kappa\ge0$ and one unit of flow between the endpoints of every prescribed pair in every round. The unit may split among finitely many walks. The load on each input edge counts every traversal across all pairs and rounds and must be at most $\kappa$.

## Sources

- Rohit Khandekar, Satish Rao, Umesh Vazirani, "Graph Partitioning using Single Commodity Flows", STOC (2006); J. ACM 56(4) (2009). The [STOC 2006 version, §3.2, p. 388](https://people.eecs.berkeley.edu/~vazirani/pubs/partitioning.pdf#page=4) obtains a matching from a single-commodity flow across a bisection. Here routing tests an already prescribed matching.
- Lorenzo Orecchia, Leonard J. Schulman, Umesh V. Vazirani, Nisheeth K. Vishnoi, "On Partitioning Graphs via Single Commodity Flows", STOC (2008). [§1, pp. 1–2](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1) gives the two-player game on a multiset union of matchings with target one. Here the horizon and positive expansion target are parameters.
