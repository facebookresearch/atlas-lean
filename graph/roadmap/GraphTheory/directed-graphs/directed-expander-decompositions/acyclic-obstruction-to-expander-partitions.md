# In an acyclic graph every partition into directed expanders consists of edgeless clusters

Let $G=(V,E)$ be a finite [acyclic](../directed-acyclic-graphs-and-topological-orders/is-acyclic.md) directed graph with $m$ arcs (parallel arcs allowed), let $\phi>0$, and let $V=X_1\sqcup\dots\sqcup X_k$ be a partition such that every induced subgraph $G[X_i]$ is a [$\phi$-expander](directed-phi-expanders.md) in the following sense: for every set $S$ of vertices, the number of arcs of $G[X_i]$ from $S$ to its complement is at least $\phi\min(\mathrm{vol}(S),\mathrm{vol}(\bar S))$, where the volume counts the arc ends of $G[X_i]$ in a set, with multiplicity. Then no $G[X_i]$ contains an arc, so all $m$ arcs join distinct clusters. In particular, for the transitive tournament on $n$ vertices (no parallel arcs, every two distinct vertices joined by an arc), every such partition has $\binom n2$ inter-cluster arcs.

## Sources

- Aaron Bernstein, Maximilian Probst Gutenberg, Thatchaphol Saranurak, "Deterministic Decremental Reachability, SCC, and Shortest Paths via Directed Expanders and Congestion Balancing", FOCS (2020), arXiv:2009.02584.
- Aurelio L. Sulser, Maximilian Probst Gutenberg, "Near-Optimal Algorithm for Directed Expander Decompositions", ICALP (2025), LIPIcs 334, 132:1-132:20, §1, after Definition 1, p. 132:2. The statement with induced arc-end volumes, the crossing conclusion and the transitive-tournament count are derived here.
