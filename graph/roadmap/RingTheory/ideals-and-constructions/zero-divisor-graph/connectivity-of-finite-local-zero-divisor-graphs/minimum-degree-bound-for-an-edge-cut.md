# Minimum-degree bound for the size of an edge cut

**Lemma (Akhtar and Lee, §3, proof of Proposition 3.4, p. 418).** Let $G$ be a finite simple graph with vertex set $V(G)$ and minimum degree $\delta(G)$. Let $S$ be a nonempty proper subset of $V(G)$ and put $k=|S|$. Suppose the set $T$ of edges between $S$ and $V(G)\setminus S$ is an edge cut, meaning an inclusion-minimal set of edges whose deletion disconnects $G$. Then

$$|T|\ge k\bigl(\delta(G)-k+1\bigr).$$

A vertex in $S$ has at most $k-1$ neighbors in $S$, so at least $\delta(G)-k+1$ of its neighbors lie outside $S$. Summing over $S$ counts each crossing edge once, at its endpoint in $S$.

## Depends on

- [Edge cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stedge-cut.md), for separation by deleting edges.
- [Minimum degree of a finite graph](../../../../GraphTheory/graph-ramsey-theory/ramsey-graphs-for-the-triangle/has-min-degree.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, p. 417, for the edge-cut convention, and §3, proof of Proposition 3.4, p. 418, for the bound involving the minimum degree and the size of the counted side.
