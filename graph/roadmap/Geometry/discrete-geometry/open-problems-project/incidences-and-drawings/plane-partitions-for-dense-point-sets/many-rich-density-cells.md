# Many cells in the density grid are rich

In the $k$ by $k$ grid from the density-cell occupancy bound, call a cell **rich** if it contains at least $n/(3k^2)$ of the $n$ sites. Under the hypotheses of that bound, at least $k^2/(3\alpha^2)$ cells are rich. A rich cell therefore contains at least $\lceil n/(3k^2)\rceil$ sites.

## Depends on

- [Occupancy bound for a cell in the density grid](occupancy-bound-for-a-density-cell.md), for the grid and the parameters $n,k,\alpha$.

## Proof depends on

- The source's own proof of Lemma 9 (p. 9:4), by counting: if fewer than $k^2/(3\alpha^2)$ cells were rich, the occupancy cap $2\alpha^2n/k^2$ would put fewer than $2n/3$ sites in rich cells, and the other cells, at most $k^2$ of them with fewer than $n/(3k^2)$ sites each, would hold fewer than $n/3$; since no site lies on a cell boundary, this accounts for fewer than $n$ sites, a contradiction.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:4, Lemma 9.
