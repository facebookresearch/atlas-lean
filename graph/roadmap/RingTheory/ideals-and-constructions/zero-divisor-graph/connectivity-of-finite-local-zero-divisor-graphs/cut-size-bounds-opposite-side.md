# Cut size bounds the side opposite a dominant vertex

**Lemma (Akhtar and Lee, §3, proof of Proposition 3.4, p. 418).** Let $G$ be a finite simple graph with vertex set $V(G)$, and let $S$ be a nonempty proper subset of $V(G)$. Suppose the set $T$ of edges between $S$ and $V(G)\setminus S$ is an edge cut, meaning an inclusion-minimal set of edges whose deletion disconnects $G$. If $V(G)\setminus S$ contains a vertex $v$ adjacent to every other vertex of $G$, then $|T|\ge |S|$.

Each vertex of $S$ is joined to $v$ by a distinct edge of $T$.

## Depends on

- [Edge cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stedge-cut.md), for separation by deleting edges.
- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md), for domination by a single vertex.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §2, p. 417, for the edge-cut convention, and §3, proof of Proposition 3.4, p. 418, for the count at the dominant vertex.
