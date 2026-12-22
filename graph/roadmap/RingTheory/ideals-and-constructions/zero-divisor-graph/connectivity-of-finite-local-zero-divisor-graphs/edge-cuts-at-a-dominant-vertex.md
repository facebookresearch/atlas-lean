# Minimum edge cuts in a graph with a dominant vertex

Let $G$ be a finite simple graph on at least two vertices. If one vertex is adjacent to every other vertex, the smallest number of edges whose removal disconnects $G$ equals its minimum vertex degree:

$$\lambda(G)=\delta(G).$$

Only one dominant vertex is required.

## Depends on

- [Edge cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stedge-cut.md)
- [Minimum degree of a finite graph](../../../../GraphTheory/graph-ramsey-theory/ramsey-graphs-for-the-triangle/has-min-degree.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md), for domination by a single vertex.

## Proof depends on

- [Edge cuts separating two vertices](../../../../GraphTheory/paths-cycles-connectivity/connectivity-cuts-and-menger/menger-s-theorem/is-stedge-cut.md)
- [Degree of a vertex](../../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Minimum degree of a finite graph](../../../../GraphTheory/graph-ramsey-theory/ramsey-graphs-for-the-triangle/has-min-degree.md)

## Expansion

For a minimum edge cut use its two sides, one containing the dominant vertex. Count the edges incident across the partition from the other side, using the minimum degree and the largest possible number of neighbors on that side. Compare with deleting all edges at a vertex of minimum degree.

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, Proposition 3.4 and its edge-counting proof, p. 418; the graphs in the paper are finite and simple.
