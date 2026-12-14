# Outdegrees in Galvin's bipartite orientation

Let $M$ be a loopless multigraph whose [underlying simple graph](../../../../paths-cycles-connectivity/eulerian-circuits/underlying.md) has disjoint sides $U$ and $D$ such that every edge has one endpoint on each side. Isolated vertices need not be assigned to a side. Let $k\in\mathbb N$ and let $\varphi$ be a proper colouring of its [line graph](../../../../paths-cycles-connectivity/eulerian-circuits/line-graph.md) with colours in $\{1,\ldots,k\}$, not necessarily using all of them, so that two distinct edges sharing an endpoint get different colours. In the *Galvin digraph* on the edges of $M$, there is an arc $e \to f$ when $e$ and $f$ share an endpoint $v$ with $v \in U$ and $\varphi(e) < \varphi(f)$, or with $v \in D$ and $\varphi(f) < \varphi(e)$. Then every edge $e$ has fewer than $k$ out-neighbours in the Galvin digraph.

## Related topics

- [Galvin's orientation for a bipartite multigraph](galvin-orientation.md): for a finite bipartite multigraph, the same rule on the line multigraph, which has one line edge for each shared endpoint, so parallel edges are joined by one arc in each direction.

## Sources

- J. McDonald, [On Galvin orientations of line graphs and list-edge-colouring](https://arxiv.org/abs/1508.01820v1), §2, p. 3, the endpoint bounds for a bipartite graph with a maximum-degree edge colouring. The statement here uses any proper colouring with the specified palette and does not require finiteness of the multigraph.
- A. Blumenthal, [On Galvin's Theorem and Stable Matchings](https://etd.auburn.edu/handle/10415/5383), Auburn University, 2016, §1.1 (König's equality) and §2.1, Lemma 2.2 (outdegree bound).
