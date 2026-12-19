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
- [Cut size bounds the side opposite a dominant vertex](cut-size-bounds-opposite-side.md)
- [Minimum-degree bound for the size of an edge cut](minimum-degree-bound-for-an-edge-cut.md)

## Expansion


The two cut bounds count, respectively, the edges from the dominant vertex to the opposite side and the edges leaving that side as forced by the minimum degree (Akhtar and Lee, §3, Proposition 3.4, p. 418). To finish, express a minimum disconnecting edge set as the crossing edges of a nontrivial partition (§2, p. 417), and apply both bounds to the side not containing the dominant vertex. Combine the bounds when that side has more than one vertex, and use its sole vertex’s degree otherwise. For the upper bound, delete the edges incident to a vertex of minimum degree (§2, Proposition 2.2, p. 417; §3, Proposition 3.4, p. 418).

## Sources

- R. Akhtar and L. Lee, [*Connectivity of the zero-divisor graph for finite rings*](https://doi.org/10.2140/involve.2016.9.415), *Involve* 9 (2016), 415–422, §3, Proposition 3.4 and its edge-counting proof, p. 418; the graphs in the paper are finite and simple.
