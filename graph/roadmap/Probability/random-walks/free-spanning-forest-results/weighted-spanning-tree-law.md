# Weighted spanning-tree law on a finite network

Let $G$ be a finite connected undirected graph with at least one vertex. Edges have distinct identities, so parallel edges and loops are allowed. Assign a positive conductance $c(e)$ to each edge. A spanning tree is a connected acyclic subgraph on all vertices, viewed as a set of edges; a loop is a cycle, as is a pair of parallel edges. For each spanning tree $t$, the weighted spanning-tree law is

$$
\mathbb P(T_G=t)=\frac{\prod_{e\in t} c(e)}{\sum_{t'\text{ spanning tree of }G}\prod_{e\in t'}c(e)}.
$$

With unit conductances the law is uniform. On a single vertex the only spanning tree is the empty edge set, with weight one. The edge identities in this convention are retained when contracting an edge set.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Benjamini, R. Lyons, Y. Peres and O. Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), 1–65, [DOI](https://doi.org/10.1214/aop/1008956321), §2, p. 5 for trees, edge identities and positive conductances, §3, p. 6 for probability proportional to the product weight, and §4, Proposition 4.2, p. 10 for the edge convention upon contraction. The same tree definition gives the empty tree for a one-vertex graph.
