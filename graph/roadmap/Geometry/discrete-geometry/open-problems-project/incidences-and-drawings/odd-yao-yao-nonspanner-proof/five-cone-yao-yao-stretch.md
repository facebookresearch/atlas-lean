# Five-cone Yao–Yao graphs have no uniform stretch bound

For every finite real $t\geq 1$, there is a finite set $P$ of distinct planar sites for which the Euclidean-weighted, undirected $YY_5(P)$ is not a geometric $t$-spanner. Use five sectors of angle $2\pi/5$ measured counterclockwise from the same positive horizontal axis at each site. In both arc selections exclude the starting ray and include the ending ray. Take the undirected graph after pruning.

## Depends on

- [Incoming-edge pruning in a Yao–Yao graph](../incoming-pruning-in-a-yao-yao-graph.md), using right-closed sectors.
- [Geometric spanner](../../../../../ComputerScience/computational-geometry/well-separated-pair-decompositions/geometric-spanner.md).

## Proof depends on

The construction in Barba et al., §4.5, uses a repeated four-site configuration that moves the connection between the two sides arbitrarily far from the original pair. Both the initial Yao choices and the incoming pruning are needed.

## Expansion

Isolate the cone membership and distance comparisons for the four-site stage of Figure 21 and how repeating it forces a detour between two sites at fixed distance. The journal article uses left-closed sectors and breaks ties arbitrarily; Jin, Li and Zhan state the result under right-closed sectors.

Derived here, not stated by the cited sources: To transfer the journal construction, reflect it across the horizontal axis. This maps each left-closed sector to a right-closed sector, preserves the lengths compared in both passes, and transports any tied choices used in the construction. Thus the closed-ray convention can be changed without treating a boundary ray as belonging to both sectors.

## Sources

- L. Barba et al., [*New and Improved Spanning Ratios for Yao Graphs*](https://doi.org/10.20382/jocg.v6i2a3), *Journal of Computational Geometry* 6(2), 19–53 (2015), §1 (p. 21) for the left-closed convention, and §4.5, Figure 21 and Theorem 20 (p. 44) for the construction and nonspanner result.
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definitions 2–3 and the paragraph following Conjecture 4 (p. 49:2), and Theorem 5 (p. 49:3) for the right-closed convention and the five-cone case.
