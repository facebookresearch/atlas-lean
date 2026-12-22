# Šoltés's problem for the Wiener index

Is the cycle $C_{11}$ on eleven vertices the only finite simple connected graph $G$, up to isomorphism, such that for every vertex $v$, the graph $G-v$ is connected and $W(G-v)=W(G)$?

Here $G-v$ is the subgraph induced by all vertices except $v$. A graph is connected if it is nonempty and every vertex is reachable from every other by a path. The Wiener index $W(H)$ of a finite connected graph $H$ is the sum, over unordered pairs of distinct vertices, of the number of edges in a shortest path between them in $H$. In particular, $W(G-v)$ uses distances measured after the deletion.

## Depends on

- [Finite simple graph](../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Vertices reachable from a vertex](../paths-cycles-connectivity/reachability-and-connectedness/reachable-finset.md)
- [Wiener index of an induced subgraph](../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/spanning-trees-steiner-trees-and-network-design/wiener-connectors/minimum-wiener-connector-wiener-index.md)
- [Cycles in a graph](../paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md)

## What would settle it

Prove that every graph with this property is isomorphic to $C_{11}$, or exhibit a graph not isomorphic to $C_{11}$ and verify both connectedness and equality of the Wiener indices for every vertex deletion.

## Status

The problem was posed by Šoltés (1991), as restated in Bok, Jedličková and Maxová (2019), Problem 1. On November 1, 2026, Dobrynin reported that $C_{11}$ was the only known example and that the problem remained open.

## Sources

- Ľ. Šoltés, [*Transmission in graphs: A bound and vertex removing*](https://dml.cz/handle/10338.dmlcz/132387), *Mathematica Slovaca* **41** (1991), 11–16, as restated in Bok, Jedličková and Maxová (2019), Problem 1.
- J. Bok, N. Jedličková, J. Maxová, [*On relaxed Šoltés's problem*](http://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/1173/683/), *Acta Mathematica Universitatis Comenianae* **88** (2019), no. 3, 475–480: Problem 1, p. 476.
- A. A. Dobrynin, [*An infinite family of graphs with Šoltés fraction uniformly above one half*](https://arxiv.org/abs/2611.01808v1), arXiv:2611.01808v1 (a preprint), Introduction, p. 1 (November 1, 2026), for the history and status of the question.
