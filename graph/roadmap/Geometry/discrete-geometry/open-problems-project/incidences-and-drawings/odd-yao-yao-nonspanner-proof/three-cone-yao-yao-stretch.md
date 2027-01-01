# Three-cone Yao–Yao graphs have no uniform stretch bound

For every finite real $t\geq 1$, there is a finite set $P$ of distinct planar sites for which the Euclidean-weighted, undirected $YY_3(P)$ is not a geometric $t$-spanner. Use three sectors of angle $2\pi/3$ measured counterclockwise from the same positive horizontal axis at each site. In both arc selections exclude the starting ray and include the ending ray. Take the undirected graph after pruning.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using right-closed sectors.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

The published account in Jin, Li and Zhan, §1, uses the earlier nonspanner examples for the undirected three-cone Yao graph $Y_3(P)$, of which $YY_3(P)$ is a subgraph.

## Expansion

Locate the original three-cone examples in El Molla's thesis and identify the finite point sets, angle and tie conventions, and pair witnessing the unbounded stretch. Separate the three-cone Yao argument from the use of subgraph inclusion: incoming pruning deletes edges, so it does not shorten an undirected shortest path.

## Sources

- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definitions 2–3 and the paragraph following Conjecture 4 (p. 49:2), and Theorem 5 (p. 49:3). The paragraph attributes the Yao examples to El Molla's 2009 Villanova master's thesis, reference [15] (p. 49:14).
- L. Barba et al., [*New and Improved Spanning Ratios for Yao Graphs*](https://doi.org/10.20382/jocg.v6i2a3), *Journal of Computational Geometry* 6(2), 19–53 (2015), §1 (p. 21) and §4.5 (p. 44), on the prior nonspanner results for $Y_3$ and $YY_3$.
