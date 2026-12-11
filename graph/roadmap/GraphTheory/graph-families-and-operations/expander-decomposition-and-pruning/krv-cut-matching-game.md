# The Khandekar-Rao-Vazirani cut-matching game

For even $n=|V|\ge2$, start with the edgeless multigraph on $V$. In each of $T$ rounds the
cut player chooses a bisection after seeing the current state. The matching player chooses
a perfect matching between the two sides. Add its edges to the state, with distinct labels
for distinct rounds, even when they join the same pair of vertices.

A cut strategy wins at target $\gamma>0$ when every response gives terminal edge expansion
at least $\gamma$. This expansion is the minimum of $|\partial S|/|S|$ over nonempty
$S\subseteq V$ with $|S|\le n/2$. Every run has finitely many edges and counts parallel edges
separately.

For fixed strategies and an input graph, routing at congestion $\kappa$ means that
$\kappa\ge0$ and each prescribed pair in each round can send one unit between its endpoints.
The unit may be split among finitely many walks. The aggregate load, counting every traversal
across all pairs and rounds, must be at most $\kappa$ on every input edge.

## Sources

- Khandekar, Rao and Vazirani, *Graph Partitioning using Single Commodity Flows*, STOC 2006, [§3.2, p. 388](https://people.eecs.berkeley.edu/~vazirani/pubs/partitioning.pdf#page=4), for obtaining a matching by decomposing a single-commodity flow across a bisection. The routing condition here tests the pairs of an already prescribed matching.
- Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity Flows*, STOC 2008, [§1, pp. 1–2 of the authors’ copy](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1), for the two-player game on the multiset union of matchings with target one. The horizon and positive expansion target are parameters here.
