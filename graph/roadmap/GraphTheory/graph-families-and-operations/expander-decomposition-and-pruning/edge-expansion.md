# Edge Expansion

For a multigraph $H$ with vertex labels in $V$, take the minimum of $|\partial_H S|/|S|$
over nonempty $S\subseteq V$ with $|S|\le n/2$. The boundary counts each edge label with
one endpoint in $S$ and one outside it, including parallel edges separately. The value is zero
if there is no admissible set. On an arbitrary multigraph an infinite boundary is assigned
cardinality zero; every boundary of a finite-round game state is finite.

## Sources

- Orecchia, Schulman, Vazirani and Vishnoi, *On Partitioning Graphs via Single Commodity Flows*, [§1, p. 1](https://theory.epfl.ch/vishnoi/Publications_files/OSVV08.pdf#page=1), for expansion on finite graphs with $n=|V|$.
