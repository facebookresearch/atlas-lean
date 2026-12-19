# Distances in the nonempty zero-divisor graph

For a commutative ring $A$ with identity and at least one nonzero zero-divisor, let $\Gamma(A)$ be its graph of nonzero zero-divisors, with distinct vertices adjacent when their product is zero. This graph is connected and has diameter at most three. Distance is the least number of edges along a path, and diameter is the supremum of the distances between vertices. A graph with one vertex has diameter zero. With at least two vertices, diameter one means that every two distinct vertices are adjacent. No value for an empty graph is being specified.

## Depends on

- [The zero-divisor graph](../zero-divisor-graph.md)
- [Vertices are the nonzero zero divisors](../exists-vertex-iff.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Weighted length of a walk](../../../../GraphTheory/paths-cycles-connectivity/walks-and-paths/walk-length.md), with unit edge lengths.

## Proof depends on

- [The zero-divisor graph](../zero-divisor-graph.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Nonzero zero divisors](../vertex.md)

## Expansion

An expansion needs the connectedness and the length-three path bound for the element graph. Section 5 takes that result as known; it does not get it from a graph-cut formula.

## Related results

- [Cut sizes and minimum degree for a zero-divisor graph](https://github.com/facebookresearch/atlas-lean/blob/c87c882e452511ef8a0b8e9c36403454b731e848/graph/roadmap/RingTheory/ideals-and-constructions/zero-divisor-graph/connectivity-of-finite-local-zero-divisor-graphs/cut-parameters.md)
- [The graph of ideals with nonzero annihilator](https://github.com/facebookresearch/atlas-lean/blob/524b73bb1c92e673fa134b2fc6972709058dbfca/graph/roadmap/RingTheory/ideals-and-constructions/zero-divisor-graph/annihilating-ideals-and-chain-conditions/ideal-vertices.md)

## Sources

- P. Nasehpour, [*Zero-divisors of content algebras*](https://arxiv.org/pdf/1006.4290v2), Archivum Mathematicum (Brno) 46 (2010), 237–249; locators in arXiv:1006.4290v2, §5, p. 8, opening paragraphs: vertex and distance conventions and the connectedness and diameter bound recalled from Anderson–Livingston, Theorem 2.3.
