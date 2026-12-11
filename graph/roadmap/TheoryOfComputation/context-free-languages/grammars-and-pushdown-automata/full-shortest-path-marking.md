# Full shortest-path marking of a pushdown graph

Let $G_{\mathcal P}$ be the configuration graph of a deterministic real-time pushdown automaton over $A$, with rank $r(v)$ the distance from $v$ to a final configuration, or $\infty$ when no final configuration is reachable. Let $\underline A$ be a disjoint copy of $A$, with copy $\underline a$ of each letter $a$.

The fully marked graph $\widetilde G_{\mathcal P}$ has the same vertices as $G_{\mathcal P}$. For each original edge $v\xrightarrow{a}w$ it has one edge with the same endpoints, labelled $\underline a$ if $r(w)<r(v)$, and $a$ otherwise. These are all its edges. At each vertex of finite positive rank, it marks every first step of a shortest path to a final configuration, including all choices in a tie. At a final vertex, it marks no outgoing edge.

## Depends on

- [Configuration graph of a deterministic real-time pushdown automaton](real-time-pushdown-configuration-graph.md)
- [Rank to a final configuration](rank-to-a-final-configuration.md)

## Proof depends on

None.

## Sources

- A. Carayol and O. Serre, [“Marking shortest paths on pushdown graphs does not preserve MSO decidability”](https://doi.org/10.1016/j.ipl.2016.04.015), *Information Processing Letters* 116 (2016), 638–643; [arXiv:1510.04000v2](https://arxiv.org/abs/1510.04000v2), §2.1, p. 5 (the two edge clauses for the full marking).
