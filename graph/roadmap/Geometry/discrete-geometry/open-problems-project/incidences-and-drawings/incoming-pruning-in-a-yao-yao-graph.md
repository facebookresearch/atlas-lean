# Incoming-edge pruning in a Yao–Yao graph

Start with the directed Yao graph $Y_k(P)$ on a finite set of distinct planar sites. For each receiver $u$ and each sector at $u$, consider only the arcs $v\to u$ already in $Y_k(P)$ for which the **sender** $v$ lies in that sector. Retain one of least Euclidean length if any such arc exists, using a fixed consistent rule for ties. Use the same sector directions and boundary convention at the receiver as in the first pass.

Forget orientations after pruning and treat opposite arcs between the same sites as a single undirected edge. The resulting Euclidean weighted graph is the Yao–Yao graph $YY_k(P)$, also called a sparse Yao graph. A sector is tested from the receiving site in the second pass; it need not have the same index as the sector at the sender in which the arc was chosen.

## Depends on

- [Directed Yao graphs on planar points](directed-yao-graph.md), including the choice of sector and distance ties.

## Sources

- J. Li and W. Zhan, [*Almost All Even Yao-Yao Graphs Are Spanners*](https://doi.org/10.4230/LIPIcs.ESA.2016.62), ESA 2016, §1, p. 62:2 (reverse Yao step).
- Y. Jin, J. Li and W. Zhan, [*Odd Yao-Yao Graphs are Not Spanners*](https://doi.org/10.4230/LIPIcs.SoCG.2018.49), SoCG 2018, Definition 3.
- [The Open Problems Project, problem 70](https://topp.openproblem.net/p70), description of the undirected graph after pruning.
