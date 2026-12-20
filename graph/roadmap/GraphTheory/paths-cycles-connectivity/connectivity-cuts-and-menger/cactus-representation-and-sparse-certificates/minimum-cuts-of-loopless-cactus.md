# Minimum cuts of a loopless weighted cactus

Let $H$ be a finite connected loopless multigraph on at least two vertices in which each edge
belongs to at most one simple cycle; two parallel edges form a cycle of length two. Give each
tree edge weight $\lambda>0$ and each cycle edge weight $\lambda/2$. The minimum weight among
nontrivial vertex bipartitions is $\lambda$. A nonempty proper vertex set attains this weight
exactly when its boundary is one tree edge or two edges on the same cycle. The number of
unordered minimum bipartitions is $t+\sum_C\binom{|C|}{2}$, where $t$ counts tree edges and
$C$ ranges over distinct cycle edge sets. Each bipartition is counted by its side containing a
fixed vertex.

## Sources

- E. A. Dinitz, A. V. Karzanov and M. V. Lomonosov, *On the Structure of the System of Minimum Edge Cuts of a Graph* (1976), [§1, p. 1 of Karzanov’s translation](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=1), for the weighting and the classification of proper and minimum cuts of a plant. The finite count is derived here, with looplessness explicit.
